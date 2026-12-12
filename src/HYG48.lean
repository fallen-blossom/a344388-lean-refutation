import FXHDig
import HYT48
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl3840 :=hlookup 3840 hVal3840
theorem hpl3840OK (v:ℕ)(lo:3840≤v)(hi:v<3860):(ha v).ok=true ∧ hpl3840 v=hv v:=hlookup_auth 3840 20 _ hCert3840 v lo hi
abbrev hpl3860 :=hlookup 3860 hVal3860
theorem hpl3860OK (v:ℕ)(lo:3860≤v)(hi:v<3880):(ha v).ok=true ∧ hpl3860 v=hv v:=hlookup_auth 3860 20 _ hCert3860 v lo hi
abbrev hpl3880 :=hlookup 3880 hVal3880
theorem hpl3880OK (v:ℕ)(lo:3880≤v)(hi:v<3900):(ha v).ok=true ∧ hpl3880 v=hv v:=hlookup_auth 3880 20 _ hCert3880 v lo hi
abbrev hpl3900 :=hlookup 3900 hVal3900
theorem hpl3900OK (v:ℕ)(lo:3900≤v)(hi:v<3920):(ha v).ok=true ∧ hpl3900 v=hv v:=hlookup_auth 3900 20 _ hCert3900 v lo hi
def findHYG48 (v:ℕ):A344388.Fixed.Box:=(if v<3880 then (if v<3860 then hpl3840 v else hpl3860 v) else (if v<3900 then hpl3880 v else hpl3900 v))
theorem findHYG48OK (v:ℕ)(lo:3840≤v)(hi:v<3920):(ha v).ok=true ∧ findHYG48 v=hv v:=by
 unfold findHYG48
 split
 · split
   · exact hpl3840OK v (by omega) (by omega)
   · exact hpl3860OK v (by omega) (by omega)
 · split
   · exact hpl3880OK v (by omega) (by omega)
   · exact hpl3900OK v (by omega) (by omega)
#print axioms findHYG48OK
end A344388.FineRun
