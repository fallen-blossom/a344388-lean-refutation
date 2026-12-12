import FXHDig
import HYT7
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl560 :=hlookup 560 hVal560
theorem hpl560OK (v:ℕ)(lo:560≤v)(hi:v<580):(ha v).ok=true ∧ hpl560 v=hv v:=hlookup_auth 560 20 _ hCert560 v lo hi
abbrev hpl580 :=hlookup 580 hVal580
theorem hpl580OK (v:ℕ)(lo:580≤v)(hi:v<600):(ha v).ok=true ∧ hpl580 v=hv v:=hlookup_auth 580 20 _ hCert580 v lo hi
abbrev hpl600 :=hlookup 600 hVal600
theorem hpl600OK (v:ℕ)(lo:600≤v)(hi:v<620):(ha v).ok=true ∧ hpl600 v=hv v:=hlookup_auth 600 20 _ hCert600 v lo hi
abbrev hpl620 :=hlookup 620 hVal620
theorem hpl620OK (v:ℕ)(lo:620≤v)(hi:v<640):(ha v).ok=true ∧ hpl620 v=hv v:=hlookup_auth 620 20 _ hCert620 v lo hi
def findHYG7 (v:ℕ):A344388.Fixed.Box:=(if v<600 then (if v<580 then hpl560 v else hpl580 v) else (if v<620 then hpl600 v else hpl620 v))
theorem findHYG7OK (v:ℕ)(lo:560≤v)(hi:v<640):(ha v).ok=true ∧ findHYG7 v=hv v:=by
 unfold findHYG7
 split
 · split
   · exact hpl560OK v (by omega) (by omega)
   · exact hpl580OK v (by omega) (by omega)
 · split
   · exact hpl600OK v (by omega) (by omega)
   · exact hpl620OK v (by omega) (by omega)
#print axioms findHYG7OK
end A344388.FineRun
