import FGCutRow9881
import FGCutRow9882
import FGCutRow9883
import FGCutRow9884
import FSShared
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
theorem fullFlag881:FineShared.flags allFastGate 881 4=true:=by
 apply List.all_eq_true.mpr
 intro t ht
 have hh:t<4:=List.mem_range.mp ht
 interval_cases t
 · exact indivGate881
 · exact indivGate882
 · exact indivGate883
 · exact indivGate884
#print axioms fullFlag881
end A344388.FineRun
