import FGCutRow9857
import FGCutRow9858
import FGCutRow9859
import FGCutRow9860
import FSShared
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
theorem fullFlag857:FineShared.flags allFastGate 857 4=true:=by
 apply List.all_eq_true.mpr
 intro t ht
 have hh:t<4:=List.mem_range.mp ht
 interval_cases t
 · exact indivGate857
 · exact indivGate858
 · exact indivGate859
 · exact indivGate860
#print axioms fullFlag857
end A344388.FineRun
