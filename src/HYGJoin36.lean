import HYG36
import HYG37
import HYG38
import HYG39
import HYG40
import HYG41
import HYG42
import HYG43
import HYG44
import HYG45
import HYG46
import HYG47
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
def findHYGJoined36 (v:ℕ):A344388.Fixed.Box:=(if v<3360 then (if v<3120 then (if v<2960 then findHYG36 v else (if v<3040 then findHYG37 v else findHYG38 v)) else (if v<3200 then findHYG39 v else (if v<3280 then findHYG40 v else findHYG41 v))) else (if v<3600 then (if v<3440 then findHYG42 v else (if v<3520 then findHYG43 v else findHYG44 v)) else (if v<3680 then findHYG45 v else (if v<3760 then findHYG46 v else findHYG47 v))))
theorem findHYGJoined36OK (v:ℕ)(lo:2880≤v)(hi:v<3840):(ha v).ok=true ∧ findHYGJoined36 v=hv v:=by
 unfold findHYGJoined36
 split
 · split
   · split
     · exact findHYG36OK v (by omega) (by omega)
     · split
       · exact findHYG37OK v (by omega) (by omega)
       · exact findHYG38OK v (by omega) (by omega)
   · split
     · exact findHYG39OK v (by omega) (by omega)
     · split
       · exact findHYG40OK v (by omega) (by omega)
       · exact findHYG41OK v (by omega) (by omega)
 · split
   · split
     · exact findHYG42OK v (by omega) (by omega)
     · split
       · exact findHYG43OK v (by omega) (by omega)
       · exact findHYG44OK v (by omega) (by omega)
   · split
     · exact findHYG45OK v (by omega) (by omega)
     · split
       · exact findHYG46OK v (by omega) (by omega)
       · exact findHYG47OK v (by omega) (by omega)
end A344388.FineRun
