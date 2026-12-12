import FYJ120
import FYJ121
import FYJ122
import FYJ123
import FYJ124
import FYJ125
import FYJ126
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
def findFYJJoined120 (v:ℕ):Column:=(if v<5038 then (if v<5028 then findFYJ120 v else (if v<5032 then findFYJ121 v else findFYJ122 v)) else (if v<5050 then (if v<5044 then findFYJ123 v else findFYJ124 v) else (if v<5059 then findFYJ125 v else findFYJ126 v)))
theorem findFYJJoined120OK (v:ℕ)(lo:5024≤v)(hi:v<5074):authentic v (findFYJJoined120 v):=by
 unfold findFYJJoined120
 split
 · split
   · exact findFYJ120OK v (by omega) (by omega)
   · split
     · exact findFYJ121OK v (by omega) (by omega)
     · exact findFYJ122OK v (by omega) (by omega)
 · split
   · split
     · exact findFYJ123OK v (by omega) (by omega)
     · exact findFYJ124OK v (by omega) (by omega)
   · split
     · exact findFYJ125OK v (by omega) (by omega)
     · exact findFYJ126OK v (by omega) (by omega)
end A344388.FineRun
