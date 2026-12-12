import FXHDig
import HYT31
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl2480 :=hlookup 2480 hVal2480
theorem hpl2480OK (v:ℕ)(lo:2480≤v)(hi:v<2500):(ha v).ok=true ∧ hpl2480 v=hv v:=hlookup_auth 2480 20 _ hCert2480 v lo hi
abbrev hpl2500 :=hlookup 2500 hVal2500
theorem hpl2500OK (v:ℕ)(lo:2500≤v)(hi:v<2520):(ha v).ok=true ∧ hpl2500 v=hv v:=hlookup_auth 2500 20 _ hCert2500 v lo hi
abbrev hpl2520 :=hlookup 2520 hVal2520
theorem hpl2520OK (v:ℕ)(lo:2520≤v)(hi:v<2540):(ha v).ok=true ∧ hpl2520 v=hv v:=hlookup_auth 2520 20 _ hCert2520 v lo hi
abbrev hpl2540 :=hlookup 2540 hVal2540
theorem hpl2540OK (v:ℕ)(lo:2540≤v)(hi:v<2560):(ha v).ok=true ∧ hpl2540 v=hv v:=hlookup_auth 2540 20 _ hCert2540 v lo hi
def findHYG31 (v:ℕ):A344388.Fixed.Box:=(if v<2520 then (if v<2500 then hpl2480 v else hpl2500 v) else (if v<2540 then hpl2520 v else hpl2540 v))
theorem findHYG31OK (v:ℕ)(lo:2480≤v)(hi:v<2560):(ha v).ok=true ∧ findHYG31 v=hv v:=by
 unfold findHYG31
 split
 · split
   · exact hpl2480OK v (by omega) (by omega)
   · exact hpl2500OK v (by omega) (by omega)
 · split
   · exact hpl2520OK v (by omega) (by omega)
   · exact hpl2540OK v (by omega) (by omega)
#print axioms findHYG31OK
end A344388.FineRun
