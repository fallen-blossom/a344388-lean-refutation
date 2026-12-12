import FXHDig
import HYT32
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl2560 :=hlookup 2560 hVal2560
theorem hpl2560OK (v:ℕ)(lo:2560≤v)(hi:v<2580):(ha v).ok=true ∧ hpl2560 v=hv v:=hlookup_auth 2560 20 _ hCert2560 v lo hi
abbrev hpl2580 :=hlookup 2580 hVal2580
theorem hpl2580OK (v:ℕ)(lo:2580≤v)(hi:v<2600):(ha v).ok=true ∧ hpl2580 v=hv v:=hlookup_auth 2580 20 _ hCert2580 v lo hi
abbrev hpl2600 :=hlookup 2600 hVal2600
theorem hpl2600OK (v:ℕ)(lo:2600≤v)(hi:v<2620):(ha v).ok=true ∧ hpl2600 v=hv v:=hlookup_auth 2600 20 _ hCert2600 v lo hi
abbrev hpl2620 :=hlookup 2620 hVal2620
theorem hpl2620OK (v:ℕ)(lo:2620≤v)(hi:v<2640):(ha v).ok=true ∧ hpl2620 v=hv v:=hlookup_auth 2620 20 _ hCert2620 v lo hi
def findHYG32 (v:ℕ):A344388.Fixed.Box:=(if v<2600 then (if v<2580 then hpl2560 v else hpl2580 v) else (if v<2620 then hpl2600 v else hpl2620 v))
theorem findHYG32OK (v:ℕ)(lo:2560≤v)(hi:v<2640):(ha v).ok=true ∧ findHYG32 v=hv v:=by
 unfold findHYG32
 split
 · split
   · exact hpl2560OK v (by omega) (by omega)
   · exact hpl2580OK v (by omega) (by omega)
 · split
   · exact hpl2600OK v (by omega) (by omega)
   · exact hpl2620OK v (by omega) (by omega)
#print axioms findHYG32OK
end A344388.FineRun
