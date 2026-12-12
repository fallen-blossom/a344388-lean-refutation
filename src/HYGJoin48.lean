import HYG48
import HYG49
import HYG50
import HYG51
import HYG52
import HYG53
import HYG54
import HYG55
import HYG56
import HYG57
import HYG58
import HYG59
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
def findHYGJoined48 (v:ℕ):A344388.Fixed.Box:=(if v<4320 then (if v<4080 then (if v<3920 then findHYG48 v else (if v<4000 then findHYG49 v else findHYG50 v)) else (if v<4160 then findHYG51 v else (if v<4240 then findHYG52 v else findHYG53 v))) else (if v<4560 then (if v<4400 then findHYG54 v else (if v<4480 then findHYG55 v else findHYG56 v)) else (if v<4640 then findHYG57 v else (if v<4720 then findHYG58 v else findHYG59 v))))
theorem findHYGJoined48OK (v:ℕ)(lo:3840≤v)(hi:v<4800):(ha v).ok=true ∧ findHYGJoined48 v=hv v:=by
 unfold findHYGJoined48
 split
 · split
   · split
     · exact findHYG48OK v (by omega) (by omega)
     · split
       · exact findHYG49OK v (by omega) (by omega)
       · exact findHYG50OK v (by omega) (by omega)
   · split
     · exact findHYG51OK v (by omega) (by omega)
     · split
       · exact findHYG52OK v (by omega) (by omega)
       · exact findHYG53OK v (by omega) (by omega)
 · split
   · split
     · exact findHYG54OK v (by omega) (by omega)
     · split
       · exact findHYG55OK v (by omega) (by omega)
       · exact findHYG56OK v (by omega) (by omega)
   · split
     · exact findHYG57OK v (by omega) (by omega)
     · split
       · exact findHYG58OK v (by omega) (by omega)
       · exact findHYG59OK v (by omega) (by omega)
end A344388.FineRun
