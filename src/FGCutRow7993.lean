import FGCutRow9893
import FGCutRow9894
import FGCutRow9895
import FGCutRow9896
import FSShared
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
theorem fullFlag893:FineShared.flags allFastGate 893 4=true:=by
 apply List.all_eq_true.mpr
 intro t ht
 have hh:t<4:=List.mem_range.mp ht
 interval_cases t
 · exact indivGate893
 · exact indivGate894
 · exact indivGate895
 · exact indivGate896
#print axioms fullFlag893
end A344388.FineRun
