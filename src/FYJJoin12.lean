import FYJ12
import FYJ13
import FYJ14
import FYJ15
import FYJ16
import FYJ17
import FYJ18
import FYJ19
import FYJ20
import FYJ21
import FYJ22
import FYJ23
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
def findFYJJoined12 (v:ℕ):Column:=(if v<1080 then (if v<900 then (if v<780 then findFYJ12 v else (if v<840 then findFYJ13 v else findFYJ14 v)) else (if v<960 then findFYJ15 v else (if v<1020 then findFYJ16 v else findFYJ17 v))) else (if v<1260 then (if v<1140 then findFYJ18 v else (if v<1200 then findFYJ19 v else findFYJ20 v)) else (if v<1320 then findFYJ21 v else (if v<1380 then findFYJ22 v else findFYJ23 v))))
theorem findFYJJoined12OK (v:ℕ)(lo:720≤v)(hi:v<1440):authentic v (findFYJJoined12 v):=by
 unfold findFYJJoined12
 split
 · split
   · split
     · exact findFYJ12OK v (by omega) (by omega)
     · split
       · exact findFYJ13OK v (by omega) (by omega)
       · exact findFYJ14OK v (by omega) (by omega)
   · split
     · exact findFYJ15OK v (by omega) (by omega)
     · split
       · exact findFYJ16OK v (by omega) (by omega)
       · exact findFYJ17OK v (by omega) (by omega)
 · split
   · split
     · exact findFYJ18OK v (by omega) (by omega)
     · split
       · exact findFYJ19OK v (by omega) (by omega)
       · exact findFYJ20OK v (by omega) (by omega)
   · split
     · exact findFYJ21OK v (by omega) (by omega)
     · split
       · exact findFYJ22OK v (by omega) (by omega)
       · exact findFYJ23OK v (by omega) (by omega)
end A344388.FineRun
