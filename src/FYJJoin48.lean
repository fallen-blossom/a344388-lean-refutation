import FYJ48
import FYJ49
import FYJ50
import FYJ51
import FYJ52
import FYJ53
import FYJ54
import FYJ55
import FYJ56
import FYJ57
import FYJ58
import FYJ59
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
def findFYJJoined48 (v:ℕ):Column:=(if v<3240 then (if v<3060 then (if v<2940 then findFYJ48 v else (if v<3000 then findFYJ49 v else findFYJ50 v)) else (if v<3120 then findFYJ51 v else (if v<3180 then findFYJ52 v else findFYJ53 v))) else (if v<3420 then (if v<3300 then findFYJ54 v else (if v<3360 then findFYJ55 v else findFYJ56 v)) else (if v<3480 then findFYJ57 v else (if v<3540 then findFYJ58 v else findFYJ59 v))))
theorem findFYJJoined48OK (v:ℕ)(lo:2880≤v)(hi:v<3600):authentic v (findFYJJoined48 v):=by
 unfold findFYJJoined48
 split
 · split
   · split
     · exact findFYJ48OK v (by omega) (by omega)
     · split
       · exact findFYJ49OK v (by omega) (by omega)
       · exact findFYJ50OK v (by omega) (by omega)
   · split
     · exact findFYJ51OK v (by omega) (by omega)
     · split
       · exact findFYJ52OK v (by omega) (by omega)
       · exact findFYJ53OK v (by omega) (by omega)
 · split
   · split
     · exact findFYJ54OK v (by omega) (by omega)
     · split
       · exact findFYJ55OK v (by omega) (by omega)
       · exact findFYJ56OK v (by omega) (by omega)
   · split
     · exact findFYJ57OK v (by omega) (by omega)
     · split
       · exact findFYJ58OK v (by omega) (by omega)
       · exact findFYJ59OK v (by omega) (by omega)
end A344388.FineRun
