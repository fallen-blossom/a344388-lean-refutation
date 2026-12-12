import FYJ108
import FYJ109
import FYJ110
import FYJ111
import FYJ112
import FYJ113
import FYJ114
import FYJ115
import FYJ116
import FYJ117
import FYJ118
import FYJ119
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
def findFYJJoined108 (v:ℕ):Column:=(if v<5001 then (if v<4992 then (if v<4984 then findFYJ108 v else (if v<4988 then findFYJ109 v else findFYJ110 v)) else (if v<4995 then findFYJ111 v else (if v<4998 then findFYJ112 v else findFYJ113 v))) else (if v<5012 then (if v<5004 then findFYJ114 v else (if v<5007 then findFYJ115 v else findFYJ116 v)) else (if v<5016 then findFYJ117 v else (if v<5020 then findFYJ118 v else findFYJ119 v))))
theorem findFYJJoined108OK (v:ℕ)(lo:4980≤v)(hi:v<5024):authentic v (findFYJJoined108 v):=by
 unfold findFYJJoined108
 split
 · split
   · split
     · exact findFYJ108OK v (by omega) (by omega)
     · split
       · exact findFYJ109OK v (by omega) (by omega)
       · exact findFYJ110OK v (by omega) (by omega)
   · split
     · exact findFYJ111OK v (by omega) (by omega)
     · split
       · exact findFYJ112OK v (by omega) (by omega)
       · exact findFYJ113OK v (by omega) (by omega)
 · split
   · split
     · exact findFYJ114OK v (by omega) (by omega)
     · split
       · exact findFYJ115OK v (by omega) (by omega)
       · exact findFYJ116OK v (by omega) (by omega)
   · split
     · exact findFYJ117OK v (by omega) (by omega)
     · split
       · exact findFYJ118OK v (by omega) (by omega)
       · exact findFYJ119OK v (by omega) (by omega)
end A344388.FineRun
