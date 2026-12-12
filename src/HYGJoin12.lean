import HYG12
import HYG13
import HYG14
import HYG15
import HYG16
import HYG17
import HYG18
import HYG19
import HYG20
import HYG21
import HYG22
import HYG23
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
def findHYGJoined12 (v:ℕ):A344388.Fixed.Box:=(if v<1440 then (if v<1200 then (if v<1040 then findHYG12 v else (if v<1120 then findHYG13 v else findHYG14 v)) else (if v<1280 then findHYG15 v else (if v<1360 then findHYG16 v else findHYG17 v))) else (if v<1680 then (if v<1520 then findHYG18 v else (if v<1600 then findHYG19 v else findHYG20 v)) else (if v<1760 then findHYG21 v else (if v<1840 then findHYG22 v else findHYG23 v))))
theorem findHYGJoined12OK (v:ℕ)(lo:960≤v)(hi:v<1920):(ha v).ok=true ∧ findHYGJoined12 v=hv v:=by
 unfold findHYGJoined12
 split
 · split
   · split
     · exact findHYG12OK v (by omega) (by omega)
     · split
       · exact findHYG13OK v (by omega) (by omega)
       · exact findHYG14OK v (by omega) (by omega)
   · split
     · exact findHYG15OK v (by omega) (by omega)
     · split
       · exact findHYG16OK v (by omega) (by omega)
       · exact findHYG17OK v (by omega) (by omega)
 · split
   · split
     · exact findHYG18OK v (by omega) (by omega)
     · split
       · exact findHYG19OK v (by omega) (by omega)
       · exact findHYG20OK v (by omega) (by omega)
   · split
     · exact findHYG21OK v (by omega) (by omega)
     · split
       · exact findHYG22OK v (by omega) (by omega)
       · exact findHYG23OK v (by omega) (by omega)
end A344388.FineRun
