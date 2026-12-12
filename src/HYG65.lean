import FXHDig
import HYT65
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl5200 :=hlookup 5200 hVal5200
theorem hpl5200OK (v:ℕ)(lo:5200≤v)(hi:v<5220):(ha v).ok=true ∧ hpl5200 v=hv v:=hlookup_auth 5200 20 _ hCert5200 v lo hi
abbrev hpl5220 :=hlookup 5220 hVal5220
theorem hpl5220OK (v:ℕ)(lo:5220≤v)(hi:v<5240):(ha v).ok=true ∧ hpl5220 v=hv v:=hlookup_auth 5220 20 _ hCert5220 v lo hi
abbrev hpl5240 :=hlookup 5240 hVal5240
theorem hpl5240OK (v:ℕ)(lo:5240≤v)(hi:v<5260):(ha v).ok=true ∧ hpl5240 v=hv v:=hlookup_auth 5240 20 _ hCert5240 v lo hi
abbrev hpl5260 :=hlookup 5260 hVal5260
theorem hpl5260OK (v:ℕ)(lo:5260≤v)(hi:v<5280):(ha v).ok=true ∧ hpl5260 v=hv v:=hlookup_auth 5260 20 _ hCert5260 v lo hi
def findHYG65 (v:ℕ):A344388.Fixed.Box:=(if v<5240 then (if v<5220 then hpl5200 v else hpl5220 v) else (if v<5260 then hpl5240 v else hpl5260 v))
theorem findHYG65OK (v:ℕ)(lo:5200≤v)(hi:v<5280):(ha v).ok=true ∧ findHYG65 v=hv v:=by
 unfold findHYG65
 split
 · split
   · exact hpl5200OK v (by omega) (by omega)
   · exact hpl5220OK v (by omega) (by omega)
 · split
   · exact hpl5240OK v (by omega) (by omega)
   · exact hpl5260OK v (by omega) (by omega)
#print axioms findHYG65OK
end A344388.FineRun
