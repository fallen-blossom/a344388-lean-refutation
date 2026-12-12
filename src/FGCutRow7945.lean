import FGCutRow9845
import FGCutRow9846
import FGCutRow9847
import FGCutRow9848
import FSShared
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
theorem fullFlag845:FineShared.flags allFastGate 845 4=true:=by
 apply List.all_eq_true.mpr
 intro t ht
 have hh:t<4:=List.mem_range.mp ht
 interval_cases t
 · exact indivGate845
 · exact indivGate846
 · exact indivGate847
 · exact indivGate848
#print axioms fullFlag845
end A344388.FineRun
