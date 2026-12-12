import FGCutRow9885
import FGCutRow9886
import FGCutRow9887
import FGCutRow9888
import FSShared
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
theorem fullFlag885:FineShared.flags allFastGate 885 4=true:=by
 apply List.all_eq_true.mpr
 intro t ht
 have hh:t<4:=List.mem_range.mp ht
 interval_cases t
 · exact indivGate885
 · exact indivGate886
 · exact indivGate887
 · exact indivGate888
#print axioms fullFlag885
end A344388.FineRun
