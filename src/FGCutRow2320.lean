import FGCutRow100
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
theorem tFlag20:FineShared.flags fastGate 20 10=true:=by decide +kernel
#print axioms tFlag20
end A344388.FineRun
