import HYG0
import HYG1
import HYG2
import HYG3
import HYG4
import HYG5
import HYG6
import HYG7
import HYG8
import HYG9
import HYG10
import HYG11
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
def findHYGJoined0 (v:ℕ):A344388.Fixed.Box:=(if v<480 then (if v<240 then (if v<80 then findHYG0 v else (if v<160 then findHYG1 v else findHYG2 v)) else (if v<320 then findHYG3 v else (if v<400 then findHYG4 v else findHYG5 v))) else (if v<720 then (if v<560 then findHYG6 v else (if v<640 then findHYG7 v else findHYG8 v)) else (if v<800 then findHYG9 v else (if v<880 then findHYG10 v else findHYG11 v))))
theorem findHYGJoined0OK (v:ℕ)(lo:0≤v)(hi:v<960):(ha v).ok=true ∧ findHYGJoined0 v=hv v:=by
 unfold findHYGJoined0
 split
 · split
   · split
     · exact findHYG0OK v (by omega) (by omega)
     · split
       · exact findHYG1OK v (by omega) (by omega)
       · exact findHYG2OK v (by omega) (by omega)
   · split
     · exact findHYG3OK v (by omega) (by omega)
     · split
       · exact findHYG4OK v (by omega) (by omega)
       · exact findHYG5OK v (by omega) (by omega)
 · split
   · split
     · exact findHYG6OK v (by omega) (by omega)
     · split
       · exact findHYG7OK v (by omega) (by omega)
       · exact findHYG8OK v (by omega) (by omega)
   · split
     · exact findHYG9OK v (by omega) (by omega)
     · split
       · exact findHYG10OK v (by omega) (by omega)
       · exact findHYG11OK v (by omega) (by omega)
end A344388.FineRun
