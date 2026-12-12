import FXHDig
import HYT10
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl800 :=hlookup 800 hVal800
theorem hpl800OK (v:ℕ)(lo:800≤v)(hi:v<820):(ha v).ok=true ∧ hpl800 v=hv v:=hlookup_auth 800 20 _ hCert800 v lo hi
abbrev hpl820 :=hlookup 820 hVal820
theorem hpl820OK (v:ℕ)(lo:820≤v)(hi:v<840):(ha v).ok=true ∧ hpl820 v=hv v:=hlookup_auth 820 20 _ hCert820 v lo hi
abbrev hpl840 :=hlookup 840 hVal840
theorem hpl840OK (v:ℕ)(lo:840≤v)(hi:v<860):(ha v).ok=true ∧ hpl840 v=hv v:=hlookup_auth 840 20 _ hCert840 v lo hi
abbrev hpl860 :=hlookup 860 hVal860
theorem hpl860OK (v:ℕ)(lo:860≤v)(hi:v<880):(ha v).ok=true ∧ hpl860 v=hv v:=hlookup_auth 860 20 _ hCert860 v lo hi
def findHYG10 (v:ℕ):A344388.Fixed.Box:=(if v<840 then (if v<820 then hpl800 v else hpl820 v) else (if v<860 then hpl840 v else hpl860 v))
theorem findHYG10OK (v:ℕ)(lo:800≤v)(hi:v<880):(ha v).ok=true ∧ findHYG10 v=hv v:=by
 unfold findHYG10
 split
 · split
   · exact hpl800OK v (by omega) (by omega)
   · exact hpl820OK v (by omega) (by omega)
 · split
   · exact hpl840OK v (by omega) (by omega)
   · exact hpl860OK v (by omega) (by omega)
#print axioms findHYG10OK
end A344388.FineRun
