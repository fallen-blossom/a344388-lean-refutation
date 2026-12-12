import FXHDig
import HYT22
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl1760 :=hlookup 1760 hVal1760
theorem hpl1760OK (v:ℕ)(lo:1760≤v)(hi:v<1780):(ha v).ok=true ∧ hpl1760 v=hv v:=hlookup_auth 1760 20 _ hCert1760 v lo hi
abbrev hpl1780 :=hlookup 1780 hVal1780
theorem hpl1780OK (v:ℕ)(lo:1780≤v)(hi:v<1800):(ha v).ok=true ∧ hpl1780 v=hv v:=hlookup_auth 1780 20 _ hCert1780 v lo hi
abbrev hpl1800 :=hlookup 1800 hVal1800
theorem hpl1800OK (v:ℕ)(lo:1800≤v)(hi:v<1820):(ha v).ok=true ∧ hpl1800 v=hv v:=hlookup_auth 1800 20 _ hCert1800 v lo hi
abbrev hpl1820 :=hlookup 1820 hVal1820
theorem hpl1820OK (v:ℕ)(lo:1820≤v)(hi:v<1840):(ha v).ok=true ∧ hpl1820 v=hv v:=hlookup_auth 1820 20 _ hCert1820 v lo hi
def findHYG22 (v:ℕ):A344388.Fixed.Box:=(if v<1800 then (if v<1780 then hpl1760 v else hpl1780 v) else (if v<1820 then hpl1800 v else hpl1820 v))
theorem findHYG22OK (v:ℕ)(lo:1760≤v)(hi:v<1840):(ha v).ok=true ∧ findHYG22 v=hv v:=by
 unfold findHYG22
 split
 · split
   · exact hpl1760OK v (by omega) (by omega)
   · exact hpl1780OK v (by omega) (by omega)
 · split
   · exact hpl1800OK v (by omega) (by omega)
   · exact hpl1820OK v (by omega) (by omega)
#print axioms findHYG22OK
end A344388.FineRun
