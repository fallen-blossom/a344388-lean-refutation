import FYJ96
import FYJ97
import FYJ98
import FYJ99
import FYJ100
import FYJ101
import FYJ102
import FYJ103
import FYJ104
import FYJ105
import FYJ106
import FYJ107
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
def findFYJJoined96 (v:ℕ):Column:=(if v<4956 then (if v<4938 then (if v<4926 then findFYJ96 v else (if v<4932 then findFYJ97 v else findFYJ98 v)) else (if v<4944 then findFYJ99 v else (if v<4950 then findFYJ100 v else findFYJ101 v))) else (if v<4968 then (if v<4960 then findFYJ102 v else (if v<4964 then findFYJ103 v else findFYJ104 v)) else (if v<4972 then findFYJ105 v else (if v<4976 then findFYJ106 v else findFYJ107 v))))
theorem findFYJJoined96OK (v:ℕ)(lo:4920≤v)(hi:v<4980):authentic v (findFYJJoined96 v):=by
 unfold findFYJJoined96
 split
 · split
   · split
     · exact findFYJ96OK v (by omega) (by omega)
     · split
       · exact findFYJ97OK v (by omega) (by omega)
       · exact findFYJ98OK v (by omega) (by omega)
   · split
     · exact findFYJ99OK v (by omega) (by omega)
     · split
       · exact findFYJ100OK v (by omega) (by omega)
       · exact findFYJ101OK v (by omega) (by omega)
 · split
   · split
     · exact findFYJ102OK v (by omega) (by omega)
     · split
       · exact findFYJ103OK v (by omega) (by omega)
       · exact findFYJ104OK v (by omega) (by omega)
   · split
     · exact findFYJ105OK v (by omega) (by omega)
     · split
       · exact findFYJ106OK v (by omega) (by omega)
       · exact findFYJ107OK v (by omega) (by omega)
end A344388.FineRun
