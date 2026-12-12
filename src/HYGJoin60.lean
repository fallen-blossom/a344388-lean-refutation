import HYG60
import HYG61
import HYG62
import HYG63
import HYG64
import HYG65
import HYG66
import HYG67
import HYG68
import HYG69
import HYG70
import HYG71
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
def findHYGJoined60 (v:ℕ):A344388.Fixed.Box:=(if v<5280 then (if v<5040 then (if v<4880 then findHYG60 v else (if v<4960 then findHYG61 v else findHYG62 v)) else (if v<5120 then findHYG63 v else (if v<5200 then findHYG64 v else findHYG65 v))) else (if v<5520 then (if v<5360 then findHYG66 v else (if v<5440 then findHYG67 v else findHYG68 v)) else (if v<5600 then findHYG69 v else (if v<5680 then findHYG70 v else findHYG71 v))))
theorem findHYGJoined60OK (v:ℕ)(lo:4800≤v)(hi:v<5760):(ha v).ok=true ∧ findHYGJoined60 v=hv v:=by
 unfold findHYGJoined60
 split
 · split
   · split
     · exact findHYG60OK v (by omega) (by omega)
     · split
       · exact findHYG61OK v (by omega) (by omega)
       · exact findHYG62OK v (by omega) (by omega)
   · split
     · exact findHYG63OK v (by omega) (by omega)
     · split
       · exact findHYG64OK v (by omega) (by omega)
       · exact findHYG65OK v (by omega) (by omega)
 · split
   · split
     · exact findHYG66OK v (by omega) (by omega)
     · split
       · exact findHYG67OK v (by omega) (by omega)
       · exact findHYG68OK v (by omega) (by omega)
   · split
     · exact findHYG69OK v (by omega) (by omega)
     · split
       · exact findHYG70OK v (by omega) (by omega)
       · exact findHYG71OK v (by omega) (by omega)
end A344388.FineRun
