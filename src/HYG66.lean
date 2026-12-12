import FXHDig
import HYT66
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl5280 :=hlookup 5280 hVal5280
theorem hpl5280OK (v:ℕ)(lo:5280≤v)(hi:v<5300):(ha v).ok=true ∧ hpl5280 v=hv v:=hlookup_auth 5280 20 _ hCert5280 v lo hi
abbrev hpl5300 :=hlookup 5300 hVal5300
theorem hpl5300OK (v:ℕ)(lo:5300≤v)(hi:v<5320):(ha v).ok=true ∧ hpl5300 v=hv v:=hlookup_auth 5300 20 _ hCert5300 v lo hi
abbrev hpl5320 :=hlookup 5320 hVal5320
theorem hpl5320OK (v:ℕ)(lo:5320≤v)(hi:v<5340):(ha v).ok=true ∧ hpl5320 v=hv v:=hlookup_auth 5320 20 _ hCert5320 v lo hi
abbrev hpl5340 :=hlookup 5340 hVal5340
theorem hpl5340OK (v:ℕ)(lo:5340≤v)(hi:v<5360):(ha v).ok=true ∧ hpl5340 v=hv v:=hlookup_auth 5340 20 _ hCert5340 v lo hi
def findHYG66 (v:ℕ):A344388.Fixed.Box:=(if v<5320 then (if v<5300 then hpl5280 v else hpl5300 v) else (if v<5340 then hpl5320 v else hpl5340 v))
theorem findHYG66OK (v:ℕ)(lo:5280≤v)(hi:v<5360):(ha v).ok=true ∧ findHYG66 v=hv v:=by
 unfold findHYG66
 split
 · split
   · exact hpl5280OK v (by omega) (by omega)
   · exact hpl5300OK v (by omega) (by omega)
 · split
   · exact hpl5320OK v (by omega) (by omega)
   · exact hpl5340OK v (by omega) (by omega)
#print axioms findHYG66OK
end A344388.FineRun
