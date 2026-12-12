import FXHDig
import HYT19
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl1520 :=hlookup 1520 hVal1520
theorem hpl1520OK (v:ℕ)(lo:1520≤v)(hi:v<1540):(ha v).ok=true ∧ hpl1520 v=hv v:=hlookup_auth 1520 20 _ hCert1520 v lo hi
abbrev hpl1540 :=hlookup 1540 hVal1540
theorem hpl1540OK (v:ℕ)(lo:1540≤v)(hi:v<1560):(ha v).ok=true ∧ hpl1540 v=hv v:=hlookup_auth 1540 20 _ hCert1540 v lo hi
abbrev hpl1560 :=hlookup 1560 hVal1560
theorem hpl1560OK (v:ℕ)(lo:1560≤v)(hi:v<1580):(ha v).ok=true ∧ hpl1560 v=hv v:=hlookup_auth 1560 20 _ hCert1560 v lo hi
abbrev hpl1580 :=hlookup 1580 hVal1580
theorem hpl1580OK (v:ℕ)(lo:1580≤v)(hi:v<1600):(ha v).ok=true ∧ hpl1580 v=hv v:=hlookup_auth 1580 20 _ hCert1580 v lo hi
def findHYG19 (v:ℕ):A344388.Fixed.Box:=(if v<1560 then (if v<1540 then hpl1520 v else hpl1540 v) else (if v<1580 then hpl1560 v else hpl1580 v))
theorem findHYG19OK (v:ℕ)(lo:1520≤v)(hi:v<1600):(ha v).ok=true ∧ findHYG19 v=hv v:=by
 unfold findHYG19
 split
 · split
   · exact hpl1520OK v (by omega) (by omega)
   · exact hpl1540OK v (by omega) (by omega)
 · split
   · exact hpl1560OK v (by omega) (by omega)
   · exact hpl1580OK v (by omega) (by omega)
#print axioms findHYG19OK
end A344388.FineRun
