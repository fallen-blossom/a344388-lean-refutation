import FXHDig
import HYT47
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl3760 :=hlookup 3760 hVal3760
theorem hpl3760OK (v:ℕ)(lo:3760≤v)(hi:v<3780):(ha v).ok=true ∧ hpl3760 v=hv v:=hlookup_auth 3760 20 _ hCert3760 v lo hi
abbrev hpl3780 :=hlookup 3780 hVal3780
theorem hpl3780OK (v:ℕ)(lo:3780≤v)(hi:v<3800):(ha v).ok=true ∧ hpl3780 v=hv v:=hlookup_auth 3780 20 _ hCert3780 v lo hi
abbrev hpl3800 :=hlookup 3800 hVal3800
theorem hpl3800OK (v:ℕ)(lo:3800≤v)(hi:v<3820):(ha v).ok=true ∧ hpl3800 v=hv v:=hlookup_auth 3800 20 _ hCert3800 v lo hi
abbrev hpl3820 :=hlookup 3820 hVal3820
theorem hpl3820OK (v:ℕ)(lo:3820≤v)(hi:v<3840):(ha v).ok=true ∧ hpl3820 v=hv v:=hlookup_auth 3820 20 _ hCert3820 v lo hi
def findHYG47 (v:ℕ):A344388.Fixed.Box:=(if v<3800 then (if v<3780 then hpl3760 v else hpl3780 v) else (if v<3820 then hpl3800 v else hpl3820 v))
theorem findHYG47OK (v:ℕ)(lo:3760≤v)(hi:v<3840):(ha v).ok=true ∧ findHYG47 v=hv v:=by
 unfold findHYG47
 split
 · split
   · exact hpl3760OK v (by omega) (by omega)
   · exact hpl3780OK v (by omega) (by omega)
 · split
   · exact hpl3800OK v (by omega) (by omega)
   · exact hpl3820OK v (by omega) (by omega)
#print axioms findHYG47OK
end A344388.FineRun
