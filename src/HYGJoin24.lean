import HYG24
import HYG25
import HYG26
import HYG27
import HYG28
import HYG29
import HYG30
import HYG31
import HYG32
import HYG33
import HYG34
import HYG35
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
def findHYGJoined24 (v:ℕ):A344388.Fixed.Box:=(if v<2400 then (if v<2160 then (if v<2000 then findHYG24 v else (if v<2080 then findHYG25 v else findHYG26 v)) else (if v<2240 then findHYG27 v else (if v<2320 then findHYG28 v else findHYG29 v))) else (if v<2640 then (if v<2480 then findHYG30 v else (if v<2560 then findHYG31 v else findHYG32 v)) else (if v<2720 then findHYG33 v else (if v<2800 then findHYG34 v else findHYG35 v))))
theorem findHYGJoined24OK (v:ℕ)(lo:1920≤v)(hi:v<2880):(ha v).ok=true ∧ findHYGJoined24 v=hv v:=by
 unfold findHYGJoined24
 split
 · split
   · split
     · exact findHYG24OK v (by omega) (by omega)
     · split
       · exact findHYG25OK v (by omega) (by omega)
       · exact findHYG26OK v (by omega) (by omega)
   · split
     · exact findHYG27OK v (by omega) (by omega)
     · split
       · exact findHYG28OK v (by omega) (by omega)
       · exact findHYG29OK v (by omega) (by omega)
 · split
   · split
     · exact findHYG30OK v (by omega) (by omega)
     · split
       · exact findHYG31OK v (by omega) (by omega)
       · exact findHYG32OK v (by omega) (by omega)
   · split
     · exact findHYG33OK v (by omega) (by omega)
     · split
       · exact findHYG34OK v (by omega) (by omega)
       · exact findHYG35OK v (by omega) (by omega)
end A344388.FineRun
