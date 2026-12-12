import FXHDig
import HYT13
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl1040 :=hlookup 1040 hVal1040
theorem hpl1040OK (v:ℕ)(lo:1040≤v)(hi:v<1060):(ha v).ok=true ∧ hpl1040 v=hv v:=hlookup_auth 1040 20 _ hCert1040 v lo hi
abbrev hpl1060 :=hlookup 1060 hVal1060
theorem hpl1060OK (v:ℕ)(lo:1060≤v)(hi:v<1080):(ha v).ok=true ∧ hpl1060 v=hv v:=hlookup_auth 1060 20 _ hCert1060 v lo hi
abbrev hpl1080 :=hlookup 1080 hVal1080
theorem hpl1080OK (v:ℕ)(lo:1080≤v)(hi:v<1100):(ha v).ok=true ∧ hpl1080 v=hv v:=hlookup_auth 1080 20 _ hCert1080 v lo hi
abbrev hpl1100 :=hlookup 1100 hVal1100
theorem hpl1100OK (v:ℕ)(lo:1100≤v)(hi:v<1120):(ha v).ok=true ∧ hpl1100 v=hv v:=hlookup_auth 1100 20 _ hCert1100 v lo hi
def findHYG13 (v:ℕ):A344388.Fixed.Box:=(if v<1080 then (if v<1060 then hpl1040 v else hpl1060 v) else (if v<1100 then hpl1080 v else hpl1100 v))
theorem findHYG13OK (v:ℕ)(lo:1040≤v)(hi:v<1120):(ha v).ok=true ∧ findHYG13 v=hv v:=by
 unfold findHYG13
 split
 · split
   · exact hpl1040OK v (by omega) (by omega)
   · exact hpl1060OK v (by omega) (by omega)
 · split
   · exact hpl1080OK v (by omega) (by omega)
   · exact hpl1100OK v (by omega) (by omega)
#print axioms findHYG13OK
end A344388.FineRun
