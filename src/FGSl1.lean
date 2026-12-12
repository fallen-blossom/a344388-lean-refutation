import FGBase
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2600
namespace A344388.FineRun
theorem ck50 : flags 50 10=true :=by decide +kernel
theorem ck60 : flags 60 10=true :=by decide +kernel
theorem ck70 : flags 70 10=true :=by decide +kernel
theorem ck80 : flags 80 10=true :=by decide +kernel
theorem ck90 : flags 90 10=true :=by decide +kernel
end A344388.FineRun
