# Specification-aware diff

`pudding diff <base> [--json]` compares your working tree's specification files (`*.law.ts`) against a Git revision (`<base>`, such as `main`, `HEAD~1`, or a commit SHA) using the TypeScript 7 compiler AST.

It reads specifications and configuration as data using your installed compiler. It does not import project modules or invoke Lean. Use it in code review and CI to see what changed in your specifications before or alongside running `pudding`.

## Usage

```sh
pudding diff main
pudding diff origin/main --json
```

`pudding diff` exits non-zero if the working directory is not a Git repository, if `<base>` does not resolve to a commit, or if no TypeScript 7 compiler (`typescript` 7 or `tsrs`) is available.

## What it detects

`pudding diff` parses `*.law.ts` files from `<base>` (read directly via `git`) and from the working tree in a single compiler batch. Formatting-only edits — whitespace, comments, quote style, numeric separators (`1_000n` vs `1000n`), redundant parentheses, and single-return guard braces — are ignored.

It recognizes top-level and `describe()`-grouped calls imported from `@bytewaveco/pudding`:

- **`law(name, domain?, callback, options?)`**
- **`reference(name, domain, actual, oracle, options?)`**
- **`contract(name, domain, fn, { requires, ensures })`**

For each specification matched by file (following Git file renames) and full name, `pudding diff` reports:

| Category                            | What changed                                                                                                                                         |
| ----------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------- |
| **added / removed**                 | Specs added to or removed from the suite (including added/removed `*.law.ts` files).                                                                 |
| **kind**                            | A spec with the same name changed between `law`, `reference`, and `contract`.                                                                        |
| **skip**                            | Mode changes via `.skip`, `.only`, `.todo`, `describe.skip`, `describe.only`, or sibling specs implicitly skipped when `.only` is added to the file. |
| **domain**                          | `domain<T>()` (or domain expression) changed, or a local `type`/`interface`/`enum` in the same `*.law.ts` file referenced by the domain changed.     |
| **guards**                          | Early-return (`if (c) return`), wrapping `if`/`else` guards, guard scope around `expect()` calls in `law()`, or `requires` in `contract()`.          |
| **assertions / ensures**            | `expect(...)` calls in `law()`, or `ensures` postconditions in `contract()`.                                                                         |
| **body / actual / oracle / target** | Non-guard callback logic or referenced file-local helpers in `law()`, `actual`/`oracle` in `reference()`, or `fn` (`target`) in `contract()`.        |
| **imports**                         | A referenced binding points to a different module or export.                                                                                         |
| **proof**                           | Authored Lean tactic scripts in `{ proof: '...' }` added, modified, or removed.                                                                      |
| **options**                         | Other option fields added, modified, or removed.                                                                                                     |

## No false claims of semantic weakening

`pudding diff` is purely syntactic and structural. It intentionally **does not** claim that a guard, assertion, or arbitrary domain change "weakened" or "strengthened" a specification:

- Two syntactically different guards (such as `a > 0n` and `a >= 1n` on integers) can be semantically equivalent.
- Guard polarity depends on control flow (`if (c) return` vs `if (c) expect(...)` vs `else`), helper indirection, and interactions with postconditions.
- Arbitrary or imported domain types cannot be ordered without full type resolution and proof.

The only directional domain facts `pudding diff` reports are syntactically exact ones after expanding simple file-local type aliases: literal `Integer<Min, Max>` interval narrowing/widening/shifting, and added/removed members of flat primitive-literal unions. Every other change is reported neutrally so reviewers inspect the exact diff rather than trusting a heuristic guess.

## Changed dependencies and caveats

A specification's meaning can change even when its `*.law.ts` file is untouched — for example when an imported function under test, helper, or domain type changes in another module.

`pudding diff` walks local imports (`import`, `export ... from`, `import()`, `import('...').T`, `/// <reference path="..." />`) and `tsconfig.json` `paths` aliases from each working-tree `*.law.ts` file and reports:

- **Direct changed dependencies**, including which imported values and types come from the changed file and which specs in the law file reference them.
- **Transitive changed dependencies**, showing the import chain (`via ...`).
- **Configuration and manifest caveats** when `pudding.config.*`, `tsconfig.json`, or `package.json`/lockfiles changed.
- **Static analysis caveats** when a `*.law.ts` file has syntax errors, dynamic `import()`, computed spec names (`law(variable, ...)`), specs inside helpers, loops or conditionals, unresolved local imports, or `.only` skipping sibling specs.

When any dependency changed, re-run `pudding` to re-verify the laws against the updated code.

## JSON output (`--json`)

With `--json`, `pudding diff` writes a `schemaVersion: 1` JSON object to stdout:

```json
{
  "schemaVersion": 1,
  "base": "main",
  "baseSha": "e62325e...",
  "compiler": "TypeScript 7.0.2",
  "files": [
    {
      "file": "examples/money.law.ts",
      "status": "modified",
      "specs": [
        {
          "status": "modified",
          "kind": "law",
          "name": "clamp stays within its bounds",
          "file": "examples/money.law.ts",
          "baseLine": 5,
          "headLine": 5,
          "baseMode": "active",
          "headMode": "active",
          "changes": [
            {
              "kind": "guards",
              "summary": "`if` guard modified (`lo <= hi` -> `lo < hi`)",
              "before": "lo <= hi",
              "after": "lo < hi"
            }
          ]
        }
      ],
      "changedDependencies": [],
      "caveats": []
    }
  ],
  "caveats": [
    "AST diff compares specification syntax and structure only; it does not prove semantic equivalence, weakening, or strengthening"
  ],
  "summary": {
    "added": 0,
    "removed": 0,
    "modified": 1,
    "filesWithChangedDependencies": 0,
    "totalBaseSpecs": 8,
    "totalHeadSpecs": 8
  },
  "durationMs": 24
}
```

## Limitations

- **AST-only (no type-checker or Lean):** Imported type definitions are not resolved across files; changes in imported type modules are surfaced as changed dependency caveats instead of inline domain diffs.
- **Static discovery:** Specs registered dynamically (non-literal names, loops, conditionals, or helper factories that wrap `law()`) cannot be matched by name and are flagged as caveats.
- **Static config:** `pudding.config.*` is read from AST without executing it; dynamic `include`/`exclude`/`tsconfig` expressions fall back to defaults and emit a caveat.
- **Rename matching:** Git file renames (`git mv` / `-M`) are matched across files, while renaming an individual spec's string name appears as a removal and an addition.
- **Alpha-renaming:** Renaming a callback parameter (e.g., `(x) => ...` to `(n) => ...`) is reported as a change because parameter names are part of counterexample output and AST structure.
- **Module resolution:** Package `exports` / conditional subpath maps inside `node_modules` are not resolved; local relative imports, `/// <reference>` directives, and local `tsconfig.json` `paths`/`baseUrl` are resolved.
