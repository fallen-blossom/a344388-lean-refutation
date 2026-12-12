import FGCutRow9861
import FGCutRow9862
import FGCutRow9863
import FGCutRow9864
import FSShared
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
theorem fullFlag861:FineShared.flags allFastGate 861 4=true:=by
 apply List.all_eq_true.mpr
 intro t ht
 have hh:t<4:=List.mem_range.mp ht
 interval_cases t
 · exact indivGate861
 · exact indivGate862
 · exact indivGate863
 · exact indivGate864
#print axioms fullFlag861
end A344388.FineRun
