import FYJ84
import FYJ85
import FYJ86
import FYJ87
import FYJ88
import FYJ89
import FYJ90
import FYJ91
import FYJ92
import FYJ93
import FYJ94
import FYJ95
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
def findFYJJoined84 (v:ℕ):Column:=(if v<4870 then (if v<4837 then (if v<4810 then findFYJ84 v else (if v<4825 then findFYJ85 v else findFYJ86 v)) else (if v<4849 then findFYJ87 v else (if v<4861 then findFYJ88 v else findFYJ89 v))) else (if v<4897 then (if v<4879 then findFYJ90 v else (if v<4888 then findFYJ91 v else findFYJ92 v)) else (if v<4906 then findFYJ93 v else (if v<4914 then findFYJ94 v else findFYJ95 v))))
theorem findFYJJoined84OK (v:ℕ)(lo:4795≤v)(hi:v<4920):authentic v (findFYJJoined84 v):=by
 unfold findFYJJoined84
 split
 · split
   · split
     · exact findFYJ84OK v (by omega) (by omega)
     · split
       · exact findFYJ85OK v (by omega) (by omega)
       · exact findFYJ86OK v (by omega) (by omega)
   · split
     · exact findFYJ87OK v (by omega) (by omega)
     · split
       · exact findFYJ88OK v (by omega) (by omega)
       · exact findFYJ89OK v (by omega) (by omega)
 · split
   · split
     · exact findFYJ90OK v (by omega) (by omega)
     · split
       · exact findFYJ91OK v (by omega) (by omega)
       · exact findFYJ92OK v (by omega) (by omega)
   · split
     · exact findFYJ93OK v (by omega) (by omega)
     · split
       · exact findFYJ94OK v (by omega) (by omega)
       · exact findFYJ95OK v (by omega) (by omega)
end A344388.FineRun
