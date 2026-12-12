import FXHDig
import HYT42
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl3360 :=hlookup 3360 hVal3360
theorem hpl3360OK (v:ℕ)(lo:3360≤v)(hi:v<3380):(ha v).ok=true ∧ hpl3360 v=hv v:=hlookup_auth 3360 20 _ hCert3360 v lo hi
abbrev hpl3380 :=hlookup 3380 hVal3380
theorem hpl3380OK (v:ℕ)(lo:3380≤v)(hi:v<3400):(ha v).ok=true ∧ hpl3380 v=hv v:=hlookup_auth 3380 20 _ hCert3380 v lo hi
abbrev hpl3400 :=hlookup 3400 hVal3400
theorem hpl3400OK (v:ℕ)(lo:3400≤v)(hi:v<3420):(ha v).ok=true ∧ hpl3400 v=hv v:=hlookup_auth 3400 20 _ hCert3400 v lo hi
abbrev hpl3420 :=hlookup 3420 hVal3420
theorem hpl3420OK (v:ℕ)(lo:3420≤v)(hi:v<3440):(ha v).ok=true ∧ hpl3420 v=hv v:=hlookup_auth 3420 20 _ hCert3420 v lo hi
def findHYG42 (v:ℕ):A344388.Fixed.Box:=(if v<3400 then (if v<3380 then hpl3360 v else hpl3380 v) else (if v<3420 then hpl3400 v else hpl3420 v))
theorem findHYG42OK (v:ℕ)(lo:3360≤v)(hi:v<3440):(ha v).ok=true ∧ findHYG42 v=hv v:=by
 unfold findHYG42
 split
 · split
   · exact hpl3360OK v (by omega) (by omega)
   · exact hpl3380OK v (by omega) (by omega)
 · split
   · exact hpl3400OK v (by omega) (by omega)
   · exact hpl3420OK v (by omega) (by omega)
#print axioms findHYG42OK
end A344388.FineRun
