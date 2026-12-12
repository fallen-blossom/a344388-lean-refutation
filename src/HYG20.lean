import FXHDig
import HYT20
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl1600 :=hlookup 1600 hVal1600
theorem hpl1600OK (v:ℕ)(lo:1600≤v)(hi:v<1620):(ha v).ok=true ∧ hpl1600 v=hv v:=hlookup_auth 1600 20 _ hCert1600 v lo hi
abbrev hpl1620 :=hlookup 1620 hVal1620
theorem hpl1620OK (v:ℕ)(lo:1620≤v)(hi:v<1640):(ha v).ok=true ∧ hpl1620 v=hv v:=hlookup_auth 1620 20 _ hCert1620 v lo hi
abbrev hpl1640 :=hlookup 1640 hVal1640
theorem hpl1640OK (v:ℕ)(lo:1640≤v)(hi:v<1660):(ha v).ok=true ∧ hpl1640 v=hv v:=hlookup_auth 1640 20 _ hCert1640 v lo hi
abbrev hpl1660 :=hlookup 1660 hVal1660
theorem hpl1660OK (v:ℕ)(lo:1660≤v)(hi:v<1680):(ha v).ok=true ∧ hpl1660 v=hv v:=hlookup_auth 1660 20 _ hCert1660 v lo hi
def findHYG20 (v:ℕ):A344388.Fixed.Box:=(if v<1640 then (if v<1620 then hpl1600 v else hpl1620 v) else (if v<1660 then hpl1640 v else hpl1660 v))
theorem findHYG20OK (v:ℕ)(lo:1600≤v)(hi:v<1680):(ha v).ok=true ∧ findHYG20 v=hv v:=by
 unfold findHYG20
 split
 · split
   · exact hpl1600OK v (by omega) (by omega)
   · exact hpl1620OK v (by omega) (by omega)
 · split
   · exact hpl1640OK v (by omega) (by omega)
   · exact hpl1660OK v (by omega) (by omega)
#print axioms findHYG20OK
end A344388.FineRun
