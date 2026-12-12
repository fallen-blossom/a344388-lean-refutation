import FYJ72
import FYJ73
import FYJ74
import FYJ75
import FYJ76
import FYJ77
import FYJ78
import FYJ79
import FYJ80
import FYJ81
import FYJ82
import FYJ83
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
def findFYJJoined72 (v:ℕ):Column:=(if v<4655 then (if v<4500 then (if v<4380 then findFYJ72 v else (if v<4440 then findFYJ73 v else findFYJ74 v)) else (if v<4560 then findFYJ75 v else (if v<4608 then findFYJ76 v else findFYJ77 v))) else (if v<4737 then (if v<4686 then findFYJ78 v else (if v<4713 then findFYJ79 v else findFYJ80 v)) else (if v<4758 then findFYJ81 v else (if v<4777 then findFYJ82 v else findFYJ83 v))))
theorem findFYJJoined72OK (v:ℕ)(lo:4320≤v)(hi:v<4795):authentic v (findFYJJoined72 v):=by
 unfold findFYJJoined72
 split
 · split
   · split
     · exact findFYJ72OK v (by omega) (by omega)
     · split
       · exact findFYJ73OK v (by omega) (by omega)
       · exact findFYJ74OK v (by omega) (by omega)
   · split
     · exact findFYJ75OK v (by omega) (by omega)
     · split
       · exact findFYJ76OK v (by omega) (by omega)
       · exact findFYJ77OK v (by omega) (by omega)
 · split
   · split
     · exact findFYJ78OK v (by omega) (by omega)
     · split
       · exact findFYJ79OK v (by omega) (by omega)
       · exact findFYJ80OK v (by omega) (by omega)
   · split
     · exact findFYJ81OK v (by omega) (by omega)
     · split
       · exact findFYJ82OK v (by omega) (by omega)
       · exact findFYJ83OK v (by omega) (by omega)
end A344388.FineRun
