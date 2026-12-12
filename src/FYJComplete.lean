import FYJJoin0
import FYJJoin12
import FYJJoin24
import FYJJoin36
import FYJJoin48
import FYJJoin60
import FYJJoin72
import FYJJoin84
import FYJJoin96
import FYJJoin108
import FYJJoin120
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
def allFYJActual (v:ℕ):Column:=(if v<3600 then (if v<1440 then (if v<720 then findFYJJoined0 v else findFYJJoined12 v) else (if v<2160 then findFYJJoined24 v else (if v<2880 then findFYJJoined36 v else findFYJJoined48 v))) else (if v<4920 then (if v<4320 then findFYJJoined60 v else (if v<4795 then findFYJJoined72 v else findFYJJoined84 v)) else (if v<4980 then findFYJJoined96 v else (if v<5024 then findFYJJoined108 v else findFYJJoined120 v))))
theorem allFYJActualOK (v:ℕ)(lo:0≤v)(hi:v<5074):authentic v (allFYJActual v):=by
 unfold allFYJActual
 split
 · split
   · split
     · exact findFYJJoined0OK v (by omega) (by omega)
     · exact findFYJJoined12OK v (by omega) (by omega)
   · split
     · exact findFYJJoined24OK v (by omega) (by omega)
     · split
       · exact findFYJJoined36OK v (by omega) (by omega)
       · exact findFYJJoined48OK v (by omega) (by omega)
 · split
   · split
     · exact findFYJJoined60OK v (by omega) (by omega)
     · split
       · exact findFYJJoined72OK v (by omega) (by omega)
       · exact findFYJJoined84OK v (by omega) (by omega)
   · split
     · exact findFYJJoined96OK v (by omega) (by omega)
     · split
       · exact findFYJJoined108OK v (by omega) (by omega)
       · exact findFYJJoined120OK v (by omega) (by omega)
#print axioms allFYJActualOK
end A344388.FineRun
