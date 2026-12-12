import FXHDig
import HYT38
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl3040 :=hlookup 3040 hVal3040
theorem hpl3040OK (v:ℕ)(lo:3040≤v)(hi:v<3060):(ha v).ok=true ∧ hpl3040 v=hv v:=hlookup_auth 3040 20 _ hCert3040 v lo hi
abbrev hpl3060 :=hlookup 3060 hVal3060
theorem hpl3060OK (v:ℕ)(lo:3060≤v)(hi:v<3080):(ha v).ok=true ∧ hpl3060 v=hv v:=hlookup_auth 3060 20 _ hCert3060 v lo hi
abbrev hpl3080 :=hlookup 3080 hVal3080
theorem hpl3080OK (v:ℕ)(lo:3080≤v)(hi:v<3100):(ha v).ok=true ∧ hpl3080 v=hv v:=hlookup_auth 3080 20 _ hCert3080 v lo hi
abbrev hpl3100 :=hlookup 3100 hVal3100
theorem hpl3100OK (v:ℕ)(lo:3100≤v)(hi:v<3120):(ha v).ok=true ∧ hpl3100 v=hv v:=hlookup_auth 3100 20 _ hCert3100 v lo hi
def findHYG38 (v:ℕ):A344388.Fixed.Box:=(if v<3080 then (if v<3060 then hpl3040 v else hpl3060 v) else (if v<3100 then hpl3080 v else hpl3100 v))
theorem findHYG38OK (v:ℕ)(lo:3040≤v)(hi:v<3120):(ha v).ok=true ∧ findHYG38 v=hv v:=by
 unfold findHYG38
 split
 · split
   · exact hpl3040OK v (by omega) (by omega)
   · exact hpl3060OK v (by omega) (by omega)
 · split
   · exact hpl3080OK v (by omega) (by omega)
   · exact hpl3100OK v (by omega) (by omega)
#print axioms findHYG38OK
end A344388.FineRun
