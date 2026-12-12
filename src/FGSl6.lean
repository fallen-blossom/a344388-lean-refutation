import FGBase
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2600
namespace A344388.FineRun
theorem ck300 : flags 300 10=true :=by decide +kernel
theorem ck310 : flags 310 10=true :=by decide +kernel
theorem ck320 : flags 320 10=true :=by decide +kernel
theorem ck330 : flags 330 5=true :=by decide +kernel
end A344388.FineRun
