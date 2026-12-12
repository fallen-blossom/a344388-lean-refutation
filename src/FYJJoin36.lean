import FYJ36
import FYJ37
import FYJ38
import FYJ39
import FYJ40
import FYJ41
import FYJ42
import FYJ43
import FYJ44
import FYJ45
import FYJ46
import FYJ47
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
def findFYJJoined36 (v:ℕ):Column:=(if v<2520 then (if v<2340 then (if v<2220 then findFYJ36 v else (if v<2280 then findFYJ37 v else findFYJ38 v)) else (if v<2400 then findFYJ39 v else (if v<2460 then findFYJ40 v else findFYJ41 v))) else (if v<2700 then (if v<2580 then findFYJ42 v else (if v<2640 then findFYJ43 v else findFYJ44 v)) else (if v<2760 then findFYJ45 v else (if v<2820 then findFYJ46 v else findFYJ47 v))))
theorem findFYJJoined36OK (v:ℕ)(lo:2160≤v)(hi:v<2880):authentic v (findFYJJoined36 v):=by
 unfold findFYJJoined36
 split
 · split
   · split
     · exact findFYJ36OK v (by omega) (by omega)
     · split
       · exact findFYJ37OK v (by omega) (by omega)
       · exact findFYJ38OK v (by omega) (by omega)
   · split
     · exact findFYJ39OK v (by omega) (by omega)
     · split
       · exact findFYJ40OK v (by omega) (by omega)
       · exact findFYJ41OK v (by omega) (by omega)
 · split
   · split
     · exact findFYJ42OK v (by omega) (by omega)
     · split
       · exact findFYJ43OK v (by omega) (by omega)
       · exact findFYJ44OK v (by omega) (by omega)
   · split
     · exact findFYJ45OK v (by omega) (by omega)
     · split
       · exact findFYJ46OK v (by omega) (by omega)
       · exact findFYJ47OK v (by omega) (by omega)
end A344388.FineRun
