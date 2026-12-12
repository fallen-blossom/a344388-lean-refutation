import FXHDig
import HYT6
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl480 :=hlookup 480 hVal480
theorem hpl480OK (v:ℕ)(lo:480≤v)(hi:v<500):(ha v).ok=true ∧ hpl480 v=hv v:=hlookup_auth 480 20 _ hCert480 v lo hi
abbrev hpl500 :=hlookup 500 hVal500
theorem hpl500OK (v:ℕ)(lo:500≤v)(hi:v<520):(ha v).ok=true ∧ hpl500 v=hv v:=hlookup_auth 500 20 _ hCert500 v lo hi
abbrev hpl520 :=hlookup 520 hVal520
theorem hpl520OK (v:ℕ)(lo:520≤v)(hi:v<540):(ha v).ok=true ∧ hpl520 v=hv v:=hlookup_auth 520 20 _ hCert520 v lo hi
abbrev hpl540 :=hlookup 540 hVal540
theorem hpl540OK (v:ℕ)(lo:540≤v)(hi:v<560):(ha v).ok=true ∧ hpl540 v=hv v:=hlookup_auth 540 20 _ hCert540 v lo hi
def findHYG6 (v:ℕ):A344388.Fixed.Box:=(if v<520 then (if v<500 then hpl480 v else hpl500 v) else (if v<540 then hpl520 v else hpl540 v))
theorem findHYG6OK (v:ℕ)(lo:480≤v)(hi:v<560):(ha v).ok=true ∧ findHYG6 v=hv v:=by
 unfold findHYG6
 split
 · split
   · exact hpl480OK v (by omega) (by omega)
   · exact hpl500OK v (by omega) (by omega)
 · split
   · exact hpl520OK v (by omega) (by omega)
   · exact hpl540OK v (by omega) (by omega)
#print axioms findHYG6OK
end A344388.FineRun
