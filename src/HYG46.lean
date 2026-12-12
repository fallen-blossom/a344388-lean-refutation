import FXHDig
import HYT46
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl3680 :=hlookup 3680 hVal3680
theorem hpl3680OK (v:ℕ)(lo:3680≤v)(hi:v<3700):(ha v).ok=true ∧ hpl3680 v=hv v:=hlookup_auth 3680 20 _ hCert3680 v lo hi
abbrev hpl3700 :=hlookup 3700 hVal3700
theorem hpl3700OK (v:ℕ)(lo:3700≤v)(hi:v<3720):(ha v).ok=true ∧ hpl3700 v=hv v:=hlookup_auth 3700 20 _ hCert3700 v lo hi
abbrev hpl3720 :=hlookup 3720 hVal3720
theorem hpl3720OK (v:ℕ)(lo:3720≤v)(hi:v<3740):(ha v).ok=true ∧ hpl3720 v=hv v:=hlookup_auth 3720 20 _ hCert3720 v lo hi
abbrev hpl3740 :=hlookup 3740 hVal3740
theorem hpl3740OK (v:ℕ)(lo:3740≤v)(hi:v<3760):(ha v).ok=true ∧ hpl3740 v=hv v:=hlookup_auth 3740 20 _ hCert3740 v lo hi
def findHYG46 (v:ℕ):A344388.Fixed.Box:=(if v<3720 then (if v<3700 then hpl3680 v else hpl3700 v) else (if v<3740 then hpl3720 v else hpl3740 v))
theorem findHYG46OK (v:ℕ)(lo:3680≤v)(hi:v<3760):(ha v).ok=true ∧ findHYG46 v=hv v:=by
 unfold findHYG46
 split
 · split
   · exact hpl3680OK v (by omega) (by omega)
   · exact hpl3700OK v (by omega) (by omega)
 · split
   · exact hpl3720OK v (by omega) (by omega)
   · exact hpl3740OK v (by omega) (by omega)
#print axioms findHYG46OK
end A344388.FineRun
