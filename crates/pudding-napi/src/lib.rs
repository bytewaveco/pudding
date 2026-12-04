use napi::bindgen_prelude::*;
use napi_derive::napi;
use pudding_core::protocol::{self, RpcRequest};
use std::panic::{AssertUnwindSafe, catch_unwind};

fn panic_reason(payload: Box<dyn std::any::Any + Send>) -> String {
    if let Some(s) = payload.downcast_ref::<&str>() {
        (*s).to_string()
    } else if let Some(s) = payload.downcast_ref::<String>() {
        s.clone()
    } else {
        "unknown panic".to_string()
    }
}

fn dispatch_rpc(request_json: &str) -> Result<String> {
    let req: RpcRequest = serde_json::from_str(request_json)
        .map_err(|e| Error::from_reason(format!("invalid RPC request JSON: {e}")))?;
    let resp = catch_unwind(AssertUnwindSafe(|| protocol::handle_rpc(req)))
        .map_err(|p| Error::from_reason(format!("pudding-core panicked: {}", panic_reason(p))))?;
    serde_json::to_string(&resp)
        .map_err(|e| Error::from_reason(format!("failed to serialize RPC response: {e}")))
}

/// Synchronous in-process RPC call into `pudding-core` (for fast operations like
/// `checks_for`, `script_problem`, and `find_input`).
#[napi]
pub fn call_rpc_sync(request_json: String) -> Result<String> {
    dispatch_rpc(&request_json)
}

pub struct AsyncRpcTask {
    request_json: String,
}

impl Task for AsyncRpcTask {
    type Output = String;
    type JsValue = String;

    fn compute(&mut self) -> Result<Self::Output> {
        dispatch_rpc(&self.request_json)
    }

    fn resolve(&mut self, _env: Env, output: Self::Output) -> Result<Self::JsValue> {
        Ok(output)
    }
}

/// Non-blocking libuv thread-pool RPC call into `pudding-core` (for Lean `prove` calls,
/// allowing Node's event loop and concurrent `Promise.all` groups to run in parallel).
#[napi]
pub fn call_rpc_async(request_json: String) -> AsyncTask<AsyncRpcTask> {
    AsyncTask::new(AsyncRpcTask { request_json })
}
