import FXHDig
import HYT69
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl5520 :=hlookup 5520 hVal5520
theorem hpl5520OK (v:ℕ)(lo:5520≤v)(hi:v<5540):(ha v).ok=true ∧ hpl5520 v=hv v:=hlookup_auth 5520 20 _ hCert5520 v lo hi
abbrev hpl5540 :=hlookup 5540 hVal5540
theorem hpl5540OK (v:ℕ)(lo:5540≤v)(hi:v<5560):(ha v).ok=true ∧ hpl5540 v=hv v:=hlookup_auth 5540 20 _ hCert5540 v lo hi
abbrev hpl5560 :=hlookup 5560 hVal5560
theorem hpl5560OK (v:ℕ)(lo:5560≤v)(hi:v<5580):(ha v).ok=true ∧ hpl5560 v=hv v:=hlookup_auth 5560 20 _ hCert5560 v lo hi
abbrev hpl5580 :=hlookup 5580 hVal5580
theorem hpl5580OK (v:ℕ)(lo:5580≤v)(hi:v<5600):(ha v).ok=true ∧ hpl5580 v=hv v:=hlookup_auth 5580 20 _ hCert5580 v lo hi
def findHYG69 (v:ℕ):A344388.Fixed.Box:=(if v<5560 then (if v<5540 then hpl5520 v else hpl5540 v) else (if v<5580 then hpl5560 v else hpl5580 v))
theorem findHYG69OK (v:ℕ)(lo:5520≤v)(hi:v<5600):(ha v).ok=true ∧ findHYG69 v=hv v:=by
 unfold findHYG69
 split
 · split
   · exact hpl5520OK v (by omega) (by omega)
   · exact hpl5540OK v (by omega) (by omega)
 · split
   · exact hpl5560OK v (by omega) (by omega)
   · exact hpl5580OK v (by omega) (by omega)
#print axioms findHYG69OK
end A344388.FineRun
