import FGCutRow9837
import FGCutRow9838
import FGCutRow9839
import FGCutRow9840
import FSShared
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
theorem fullFlag837:FineShared.flags allFastGate 837 4=true:=by
 apply List.all_eq_true.mpr
 intro t ht
 have hh:t<4:=List.mem_range.mp ht
 interval_cases t
 · exact indivGate837
 · exact indivGate838
 · exact indivGate839
 · exact indivGate840
#print axioms fullFlag837
end A344388.FineRun
