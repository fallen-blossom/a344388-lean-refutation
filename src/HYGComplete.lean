import HYGJoin0
import HYGJoin12
import HYGJoin24
import HYGJoin36
import HYGJoin48
import HYGJoin60
import HYGJoin72
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
def allHYGActual (v:ℕ):A344388.Fixed.Box:=(if v<2880 then (if v<960 then findHYGJoined0 v else (if v<1920 then findHYGJoined12 v else findHYGJoined24 v)) else (if v<4800 then (if v<3840 then findHYGJoined36 v else findHYGJoined48 v) else (if v<5760 then findHYGJoined60 v else findHYGJoined72 v)))
theorem allHYGActualOK (v:ℕ)(lo:0≤v)(hi:v<5981):(ha v).ok=true ∧ allHYGActual v=hv v:=by
 unfold allHYGActual
 split
 · split
   · exact findHYGJoined0OK v (by omega) (by omega)
   · split
     · exact findHYGJoined12OK v (by omega) (by omega)
     · exact findHYGJoined24OK v (by omega) (by omega)
 · split
   · split
     · exact findHYGJoined36OK v (by omega) (by omega)
     · exact findHYGJoined48OK v (by omega) (by omega)
   · split
     · exact findHYGJoined60OK v (by omega) (by omega)
     · exact findHYGJoined72OK v (by omega) (by omega)
#print axioms allHYGActualOK
end A344388.FineRun
