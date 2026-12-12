import FGCutRow9877
import FGCutRow9878
import FGCutRow9879
import FGCutRow9880
import FSShared
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
theorem fullFlag877:FineShared.flags allFastGate 877 4=true:=by
 apply List.all_eq_true.mpr
 intro t ht
 have hh:t<4:=List.mem_range.mp ht
 interval_cases t
 · exact indivGate877
 · exact indivGate878
 · exact indivGate879
 · exact indivGate880
#print axioms fullFlag877
end A344388.FineRun
