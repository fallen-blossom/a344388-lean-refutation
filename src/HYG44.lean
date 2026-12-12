import FXHDig
import HYT44
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl3520 :=hlookup 3520 hVal3520
theorem hpl3520OK (v:ℕ)(lo:3520≤v)(hi:v<3540):(ha v).ok=true ∧ hpl3520 v=hv v:=hlookup_auth 3520 20 _ hCert3520 v lo hi
abbrev hpl3540 :=hlookup 3540 hVal3540
theorem hpl3540OK (v:ℕ)(lo:3540≤v)(hi:v<3560):(ha v).ok=true ∧ hpl3540 v=hv v:=hlookup_auth 3540 20 _ hCert3540 v lo hi
abbrev hpl3560 :=hlookup 3560 hVal3560
theorem hpl3560OK (v:ℕ)(lo:3560≤v)(hi:v<3580):(ha v).ok=true ∧ hpl3560 v=hv v:=hlookup_auth 3560 20 _ hCert3560 v lo hi
abbrev hpl3580 :=hlookup 3580 hVal3580
theorem hpl3580OK (v:ℕ)(lo:3580≤v)(hi:v<3600):(ha v).ok=true ∧ hpl3580 v=hv v:=hlookup_auth 3580 20 _ hCert3580 v lo hi
def findHYG44 (v:ℕ):A344388.Fixed.Box:=(if v<3560 then (if v<3540 then hpl3520 v else hpl3540 v) else (if v<3580 then hpl3560 v else hpl3580 v))
theorem findHYG44OK (v:ℕ)(lo:3520≤v)(hi:v<3600):(ha v).ok=true ∧ findHYG44 v=hv v:=by
 unfold findHYG44
 split
 · split
   · exact hpl3520OK v (by omega) (by omega)
   · exact hpl3540OK v (by omega) (by omega)
 · split
   · exact hpl3560OK v (by omega) (by omega)
   · exact hpl3580OK v (by omega) (by omega)
#print axioms findHYG44OK
end A344388.FineRun
