import FGBase
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2600
namespace A344388.FineRun
theorem ck0 : flags 0 10=true :=by decide +kernel
theorem ck10 : flags 10 10=true :=by decide +kernel
theorem ck20 : flags 20 10=true :=by decide +kernel
theorem ck30 : flags 30 10=true :=by decide +kernel
theorem ck40 : flags 40 10=true :=by decide +kernel
end A344388.FineRun
