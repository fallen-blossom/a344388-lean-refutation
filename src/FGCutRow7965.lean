import FGCutRow9865
import FGCutRow9866
import FGCutRow9867
import FGCutRow9868
import FSShared
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
theorem fullFlag865:FineShared.flags allFastGate 865 4=true:=by
 apply List.all_eq_true.mpr
 intro t ht
 have hh:t<4:=List.mem_range.mp ht
 interval_cases t
 · exact indivGate865
 · exact indivGate866
 · exact indivGate867
 · exact indivGate868
#print axioms fullFlag865
end A344388.FineRun
