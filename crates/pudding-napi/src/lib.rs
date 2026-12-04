use napi::bindgen_prelude::*;
use napi_derive::napi;
use pudding_core::protocol::{self, RpcRequest};

/// Synchronous in-process RPC call into `pudding-core` (for fast operations like
/// `checks_for`, `script_problem`, and `find_input`).
#[napi]
pub fn call_rpc_sync(request_json: String) -> Result<String> {
    let req: RpcRequest = serde_json::from_str(&request_json)
        .map_err(|e| Error::from_reason(format!("invalid RPC request JSON: {e}")))?;
    let resp = protocol::handle_rpc(req);
    serde_json::to_string(&resp)
        .map_err(|e| Error::from_reason(format!("failed to serialize RPC response: {e}")))
}

pub struct AsyncRpcTask {
    request_json: String,
}

impl Task for AsyncRpcTask {
    type Output = String;
    type JsValue = String;

    fn compute(&mut self) -> Result<Self::Output> {
        let req: RpcRequest = serde_json::from_str(&self.request_json)
            .map_err(|e| Error::from_reason(format!("invalid RPC request JSON: {e}")))?;
        let resp = protocol::handle_rpc(req);
        serde_json::to_string(&resp)
            .map_err(|e| Error::from_reason(format!("failed to serialize RPC response: {e}")))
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
