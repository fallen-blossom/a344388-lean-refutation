import FXHDig
import HYT23
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl1840 :=hlookup 1840 hVal1840
theorem hpl1840OK (v:ℕ)(lo:1840≤v)(hi:v<1860):(ha v).ok=true ∧ hpl1840 v=hv v:=hlookup_auth 1840 20 _ hCert1840 v lo hi
abbrev hpl1860 :=hlookup 1860 hVal1860
theorem hpl1860OK (v:ℕ)(lo:1860≤v)(hi:v<1880):(ha v).ok=true ∧ hpl1860 v=hv v:=hlookup_auth 1860 20 _ hCert1860 v lo hi
abbrev hpl1880 :=hlookup 1880 hVal1880
theorem hpl1880OK (v:ℕ)(lo:1880≤v)(hi:v<1900):(ha v).ok=true ∧ hpl1880 v=hv v:=hlookup_auth 1880 20 _ hCert1880 v lo hi
abbrev hpl1900 :=hlookup 1900 hVal1900
theorem hpl1900OK (v:ℕ)(lo:1900≤v)(hi:v<1920):(ha v).ok=true ∧ hpl1900 v=hv v:=hlookup_auth 1900 20 _ hCert1900 v lo hi
def findHYG23 (v:ℕ):A344388.Fixed.Box:=(if v<1880 then (if v<1860 then hpl1840 v else hpl1860 v) else (if v<1900 then hpl1880 v else hpl1900 v))
theorem findHYG23OK (v:ℕ)(lo:1840≤v)(hi:v<1920):(ha v).ok=true ∧ findHYG23 v=hv v:=by
 unfold findHYG23
 split
 · split
   · exact hpl1840OK v (by omega) (by omega)
   · exact hpl1860OK v (by omega) (by omega)
 · split
   · exact hpl1880OK v (by omega) (by omega)
   · exact hpl1900OK v (by omega) (by omega)
#print axioms findHYG23OK
end A344388.FineRun
