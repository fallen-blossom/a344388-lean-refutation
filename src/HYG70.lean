import FXHDig
import HYT70
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl5600 :=hlookup 5600 hVal5600
theorem hpl5600OK (v:ℕ)(lo:5600≤v)(hi:v<5620):(ha v).ok=true ∧ hpl5600 v=hv v:=hlookup_auth 5600 20 _ hCert5600 v lo hi
abbrev hpl5620 :=hlookup 5620 hVal5620
theorem hpl5620OK (v:ℕ)(lo:5620≤v)(hi:v<5640):(ha v).ok=true ∧ hpl5620 v=hv v:=hlookup_auth 5620 20 _ hCert5620 v lo hi
abbrev hpl5640 :=hlookup 5640 hVal5640
theorem hpl5640OK (v:ℕ)(lo:5640≤v)(hi:v<5660):(ha v).ok=true ∧ hpl5640 v=hv v:=hlookup_auth 5640 20 _ hCert5640 v lo hi
abbrev hpl5660 :=hlookup 5660 hVal5660
theorem hpl5660OK (v:ℕ)(lo:5660≤v)(hi:v<5680):(ha v).ok=true ∧ hpl5660 v=hv v:=hlookup_auth 5660 20 _ hCert5660 v lo hi
def findHYG70 (v:ℕ):A344388.Fixed.Box:=(if v<5640 then (if v<5620 then hpl5600 v else hpl5620 v) else (if v<5660 then hpl5640 v else hpl5660 v))
theorem findHYG70OK (v:ℕ)(lo:5600≤v)(hi:v<5680):(ha v).ok=true ∧ findHYG70 v=hv v:=by
 unfold findHYG70
 split
 · split
   · exact hpl5600OK v (by omega) (by omega)
   · exact hpl5620OK v (by omega) (by omega)
 · split
   · exact hpl5640OK v (by omega) (by omega)
   · exact hpl5660OK v (by omega) (by omega)
#print axioms findHYG70OK
end A344388.FineRun
