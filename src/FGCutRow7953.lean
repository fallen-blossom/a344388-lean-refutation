import FGCutRow9853
import FGCutRow9854
import FGCutRow9855
import FGCutRow9856
import FSShared
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
theorem fullFlag853:FineShared.flags allFastGate 853 4=true:=by
 apply List.all_eq_true.mpr
 intro t ht
 have hh:t<4:=List.mem_range.mp ht
 interval_cases t
 · exact indivGate853
 · exact indivGate854
 · exact indivGate855
 · exact indivGate856
#print axioms fullFlag853
end A344388.FineRun
