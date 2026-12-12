import FGCutRow9873
import FGCutRow9874
import FGCutRow9875
import FGCutRow9876
import FSShared
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
theorem fullFlag873:FineShared.flags allFastGate 873 4=true:=by
 apply List.all_eq_true.mpr
 intro t ht
 have hh:t<4:=List.mem_range.mp ht
 interval_cases t
 · exact indivGate873
 · exact indivGate874
 · exact indivGate875
 · exact indivGate876
#print axioms fullFlag873
end A344388.FineRun
