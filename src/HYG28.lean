import FXHDig
import HYT28
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl2240 :=hlookup 2240 hVal2240
theorem hpl2240OK (v:ℕ)(lo:2240≤v)(hi:v<2260):(ha v).ok=true ∧ hpl2240 v=hv v:=hlookup_auth 2240 20 _ hCert2240 v lo hi
abbrev hpl2260 :=hlookup 2260 hVal2260
theorem hpl2260OK (v:ℕ)(lo:2260≤v)(hi:v<2280):(ha v).ok=true ∧ hpl2260 v=hv v:=hlookup_auth 2260 20 _ hCert2260 v lo hi
abbrev hpl2280 :=hlookup 2280 hVal2280
theorem hpl2280OK (v:ℕ)(lo:2280≤v)(hi:v<2300):(ha v).ok=true ∧ hpl2280 v=hv v:=hlookup_auth 2280 20 _ hCert2280 v lo hi
abbrev hpl2300 :=hlookup 2300 hVal2300
theorem hpl2300OK (v:ℕ)(lo:2300≤v)(hi:v<2320):(ha v).ok=true ∧ hpl2300 v=hv v:=hlookup_auth 2300 20 _ hCert2300 v lo hi
def findHYG28 (v:ℕ):A344388.Fixed.Box:=(if v<2280 then (if v<2260 then hpl2240 v else hpl2260 v) else (if v<2300 then hpl2280 v else hpl2300 v))
theorem findHYG28OK (v:ℕ)(lo:2240≤v)(hi:v<2320):(ha v).ok=true ∧ findHYG28 v=hv v:=by
 unfold findHYG28
 split
 · split
   · exact hpl2240OK v (by omega) (by omega)
   · exact hpl2260OK v (by omega) (by omega)
 · split
   · exact hpl2280OK v (by omega) (by omega)
   · exact hpl2300OK v (by omega) (by omega)
#print axioms findHYG28OK
end A344388.FineRun
