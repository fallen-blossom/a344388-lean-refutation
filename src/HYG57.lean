import FXHDig
import HYT57
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl4560 :=hlookup 4560 hVal4560
theorem hpl4560OK (v:ℕ)(lo:4560≤v)(hi:v<4580):(ha v).ok=true ∧ hpl4560 v=hv v:=hlookup_auth 4560 20 _ hCert4560 v lo hi
abbrev hpl4580 :=hlookup 4580 hVal4580
theorem hpl4580OK (v:ℕ)(lo:4580≤v)(hi:v<4600):(ha v).ok=true ∧ hpl4580 v=hv v:=hlookup_auth 4580 20 _ hCert4580 v lo hi
abbrev hpl4600 :=hlookup 4600 hVal4600
theorem hpl4600OK (v:ℕ)(lo:4600≤v)(hi:v<4620):(ha v).ok=true ∧ hpl4600 v=hv v:=hlookup_auth 4600 20 _ hCert4600 v lo hi
abbrev hpl4620 :=hlookup 4620 hVal4620
theorem hpl4620OK (v:ℕ)(lo:4620≤v)(hi:v<4640):(ha v).ok=true ∧ hpl4620 v=hv v:=hlookup_auth 4620 20 _ hCert4620 v lo hi
def findHYG57 (v:ℕ):A344388.Fixed.Box:=(if v<4600 then (if v<4580 then hpl4560 v else hpl4580 v) else (if v<4620 then hpl4600 v else hpl4620 v))
theorem findHYG57OK (v:ℕ)(lo:4560≤v)(hi:v<4640):(ha v).ok=true ∧ findHYG57 v=hv v:=by
 unfold findHYG57
 split
 · split
   · exact hpl4560OK v (by omega) (by omega)
   · exact hpl4580OK v (by omega) (by omega)
 · split
   · exact hpl4600OK v (by omega) (by omega)
   · exact hpl4620OK v (by omega) (by omega)
#print axioms findHYG57OK
end A344388.FineRun
