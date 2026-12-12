import FGCutRow9849
import FGCutRow9850
import FGCutRow9851
import FGCutRow9852
import FSShared
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
theorem fullFlag849:FineShared.flags allFastGate 849 4=true:=by
 apply List.all_eq_true.mpr
 intro t ht
 have hh:t<4:=List.mem_range.mp ht
 interval_cases t
 · exact indivGate849
 · exact indivGate850
 · exact indivGate851
 · exact indivGate852
#print axioms fullFlag849
end A344388.FineRun
