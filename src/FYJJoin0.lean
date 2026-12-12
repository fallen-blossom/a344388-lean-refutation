import FYJ0
import FYJ1
import FYJ2
import FYJ3
import FYJ4
import FYJ5
import FYJ6
import FYJ7
import FYJ8
import FYJ9
import FYJ10
import FYJ11
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
def findFYJJoined0 (v:ℕ):Column:=(if v<360 then (if v<180 then (if v<60 then findFYJ0 v else (if v<120 then findFYJ1 v else findFYJ2 v)) else (if v<240 then findFYJ3 v else (if v<300 then findFYJ4 v else findFYJ5 v))) else (if v<540 then (if v<420 then findFYJ6 v else (if v<480 then findFYJ7 v else findFYJ8 v)) else (if v<600 then findFYJ9 v else (if v<660 then findFYJ10 v else findFYJ11 v))))
theorem findFYJJoined0OK (v:ℕ)(lo:0≤v)(hi:v<720):authentic v (findFYJJoined0 v):=by
 unfold findFYJJoined0
 split
 · split
   · split
     · exact findFYJ0OK v (by omega) (by omega)
     · split
       · exact findFYJ1OK v (by omega) (by omega)
       · exact findFYJ2OK v (by omega) (by omega)
   · split
     · exact findFYJ3OK v (by omega) (by omega)
     · split
       · exact findFYJ4OK v (by omega) (by omega)
       · exact findFYJ5OK v (by omega) (by omega)
 · split
   · split
     · exact findFYJ6OK v (by omega) (by omega)
     · split
       · exact findFYJ7OK v (by omega) (by omega)
       · exact findFYJ8OK v (by omega) (by omega)
   · split
     · exact findFYJ9OK v (by omega) (by omega)
     · split
       · exact findFYJ10OK v (by omega) (by omega)
       · exact findFYJ11OK v (by omega) (by omega)
end A344388.FineRun
