import FYJ60
import FYJ61
import FYJ62
import FYJ63
import FYJ64
import FYJ65
import FYJ66
import FYJ67
import FYJ68
import FYJ69
import FYJ70
import FYJ71
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
def findFYJJoined60 (v:ℕ):Column:=(if v<3960 then (if v<3780 then (if v<3660 then findFYJ60 v else (if v<3720 then findFYJ61 v else findFYJ62 v)) else (if v<3840 then findFYJ63 v else (if v<3900 then findFYJ64 v else findFYJ65 v))) else (if v<4140 then (if v<4020 then findFYJ66 v else (if v<4080 then findFYJ67 v else findFYJ68 v)) else (if v<4200 then findFYJ69 v else (if v<4260 then findFYJ70 v else findFYJ71 v))))
theorem findFYJJoined60OK (v:ℕ)(lo:3600≤v)(hi:v<4320):authentic v (findFYJJoined60 v):=by
 unfold findFYJJoined60
 split
 · split
   · split
     · exact findFYJ60OK v (by omega) (by omega)
     · split
       · exact findFYJ61OK v (by omega) (by omega)
       · exact findFYJ62OK v (by omega) (by omega)
   · split
     · exact findFYJ63OK v (by omega) (by omega)
     · split
       · exact findFYJ64OK v (by omega) (by omega)
       · exact findFYJ65OK v (by omega) (by omega)
 · split
   · split
     · exact findFYJ66OK v (by omega) (by omega)
     · split
       · exact findFYJ67OK v (by omega) (by omega)
       · exact findFYJ68OK v (by omega) (by omega)
   · split
     · exact findFYJ69OK v (by omega) (by omega)
     · split
       · exact findFYJ70OK v (by omega) (by omega)
       · exact findFYJ71OK v (by omega) (by omega)
end A344388.FineRun
