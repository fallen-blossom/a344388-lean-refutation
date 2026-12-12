import FGCutRow9889
import FGCutRow9890
import FGCutRow9891
import FGCutRow9892
import FSShared
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
theorem fullFlag889:FineShared.flags allFastGate 889 4=true:=by
 apply List.all_eq_true.mpr
 intro t ht
 have hh:t<4:=List.mem_range.mp ht
 interval_cases t
 · exact indivGate889
 · exact indivGate890
 · exact indivGate891
 · exact indivGate892
#print axioms fullFlag889
end A344388.FineRun
