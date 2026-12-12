import FGCutRow9869
import FGCutRow9870
import FGCutRow9871
import FGCutRow9872
import FSShared
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
theorem fullFlag869:FineShared.flags allFastGate 869 4=true:=by
 apply List.all_eq_true.mpr
 intro t ht
 have hh:t<4:=List.mem_range.mp ht
 interval_cases t
 · exact indivGate869
 · exact indivGate870
 · exact indivGate871
 · exact indivGate872
#print axioms fullFlag869
end A344388.FineRun
