import FXHDig
import HYT43
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl3440 :=hlookup 3440 hVal3440
theorem hpl3440OK (v:ℕ)(lo:3440≤v)(hi:v<3460):(ha v).ok=true ∧ hpl3440 v=hv v:=hlookup_auth 3440 20 _ hCert3440 v lo hi
abbrev hpl3460 :=hlookup 3460 hVal3460
theorem hpl3460OK (v:ℕ)(lo:3460≤v)(hi:v<3480):(ha v).ok=true ∧ hpl3460 v=hv v:=hlookup_auth 3460 20 _ hCert3460 v lo hi
abbrev hpl3480 :=hlookup 3480 hVal3480
theorem hpl3480OK (v:ℕ)(lo:3480≤v)(hi:v<3500):(ha v).ok=true ∧ hpl3480 v=hv v:=hlookup_auth 3480 20 _ hCert3480 v lo hi
abbrev hpl3500 :=hlookup 3500 hVal3500
theorem hpl3500OK (v:ℕ)(lo:3500≤v)(hi:v<3520):(ha v).ok=true ∧ hpl3500 v=hv v:=hlookup_auth 3500 20 _ hCert3500 v lo hi
def findHYG43 (v:ℕ):A344388.Fixed.Box:=(if v<3480 then (if v<3460 then hpl3440 v else hpl3460 v) else (if v<3500 then hpl3480 v else hpl3500 v))
theorem findHYG43OK (v:ℕ)(lo:3440≤v)(hi:v<3520):(ha v).ok=true ∧ findHYG43 v=hv v:=by
 unfold findHYG43
 split
 · split
   · exact hpl3440OK v (by omega) (by omega)
   · exact hpl3460OK v (by omega) (by omega)
 · split
   · exact hpl3480OK v (by omega) (by omega)
   · exact hpl3500OK v (by omega) (by omega)
#print axioms findHYG43OK
end A344388.FineRun
