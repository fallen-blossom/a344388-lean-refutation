import FXHDig
import HYT56
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl4480 :=hlookup 4480 hVal4480
theorem hpl4480OK (v:ℕ)(lo:4480≤v)(hi:v<4500):(ha v).ok=true ∧ hpl4480 v=hv v:=hlookup_auth 4480 20 _ hCert4480 v lo hi
abbrev hpl4500 :=hlookup 4500 hVal4500
theorem hpl4500OK (v:ℕ)(lo:4500≤v)(hi:v<4520):(ha v).ok=true ∧ hpl4500 v=hv v:=hlookup_auth 4500 20 _ hCert4500 v lo hi
abbrev hpl4520 :=hlookup 4520 hVal4520
theorem hpl4520OK (v:ℕ)(lo:4520≤v)(hi:v<4540):(ha v).ok=true ∧ hpl4520 v=hv v:=hlookup_auth 4520 20 _ hCert4520 v lo hi
abbrev hpl4540 :=hlookup 4540 hVal4540
theorem hpl4540OK (v:ℕ)(lo:4540≤v)(hi:v<4560):(ha v).ok=true ∧ hpl4540 v=hv v:=hlookup_auth 4540 20 _ hCert4540 v lo hi
def findHYG56 (v:ℕ):A344388.Fixed.Box:=(if v<4520 then (if v<4500 then hpl4480 v else hpl4500 v) else (if v<4540 then hpl4520 v else hpl4540 v))
theorem findHYG56OK (v:ℕ)(lo:4480≤v)(hi:v<4560):(ha v).ok=true ∧ findHYG56 v=hv v:=by
 unfold findHYG56
 split
 · split
   · exact hpl4480OK v (by omega) (by omega)
   · exact hpl4500OK v (by omega) (by omega)
 · split
   · exact hpl4520OK v (by omega) (by omega)
   · exact hpl4540OK v (by omega) (by omega)
#print axioms findHYG56OK
end A344388.FineRun
