import FGCutRow9841
import FGCutRow9842
import FGCutRow9843
import FGCutRow9844
import FSShared
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
theorem fullFlag841:FineShared.flags allFastGate 841 4=true:=by
 apply List.all_eq_true.mpr
 intro t ht
 have hh:t<4:=List.mem_range.mp ht
 interval_cases t
 · exact indivGate841
 · exact indivGate842
 · exact indivGate843
 · exact indivGate844
#print axioms fullFlag841
end A344388.FineRun
