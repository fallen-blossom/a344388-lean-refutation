import HYG72
import HYG73
import HYG74
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
def findHYGJoined72 (v:ℕ):A344388.Fixed.Box:=(if v<5840 then findHYG72 v else (if v<5920 then findHYG73 v else findHYG74 v))
theorem findHYGJoined72OK (v:ℕ)(lo:5760≤v)(hi:v<5981):(ha v).ok=true ∧ findHYGJoined72 v=hv v:=by
 unfold findHYGJoined72
 split
 · exact findHYG72OK v (by omega) (by omega)
 · split
   · exact findHYG73OK v (by omega) (by omega)
   · exact findHYG74OK v (by omega) (by omega)
end A344388.FineRun
