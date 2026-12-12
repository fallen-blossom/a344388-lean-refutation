import FYJ24
import FYJ25
import FYJ26
import FYJ27
import FYJ28
import FYJ29
import FYJ30
import FYJ31
import FYJ32
import FYJ33
import FYJ34
import FYJ35
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
def findFYJJoined24 (v:ℕ):Column:=(if v<1800 then (if v<1620 then (if v<1500 then findFYJ24 v else (if v<1560 then findFYJ25 v else findFYJ26 v)) else (if v<1680 then findFYJ27 v else (if v<1740 then findFYJ28 v else findFYJ29 v))) else (if v<1980 then (if v<1860 then findFYJ30 v else (if v<1920 then findFYJ31 v else findFYJ32 v)) else (if v<2040 then findFYJ33 v else (if v<2100 then findFYJ34 v else findFYJ35 v))))
theorem findFYJJoined24OK (v:ℕ)(lo:1440≤v)(hi:v<2160):authentic v (findFYJJoined24 v):=by
 unfold findFYJJoined24
 split
 · split
   · split
     · exact findFYJ24OK v (by omega) (by omega)
     · split
       · exact findFYJ25OK v (by omega) (by omega)
       · exact findFYJ26OK v (by omega) (by omega)
   · split
     · exact findFYJ27OK v (by omega) (by omega)
     · split
       · exact findFYJ28OK v (by omega) (by omega)
       · exact findFYJ29OK v (by omega) (by omega)
 · split
   · split
     · exact findFYJ30OK v (by omega) (by omega)
     · split
       · exact findFYJ31OK v (by omega) (by omega)
       · exact findFYJ32OK v (by omega) (by omega)
   · split
     · exact findFYJ33OK v (by omega) (by omega)
     · split
       · exact findFYJ34OK v (by omega) (by omega)
       · exact findFYJ35OK v (by omega) (by omega)
end A344388.FineRun
