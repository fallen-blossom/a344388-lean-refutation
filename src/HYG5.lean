import FXHDig
import HYT5
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl400 :=hlookup 400 hVal400
theorem hpl400OK (v:ℕ)(lo:400≤v)(hi:v<420):(ha v).ok=true ∧ hpl400 v=hv v:=hlookup_auth 400 20 _ hCert400 v lo hi
abbrev hpl420 :=hlookup 420 hVal420
theorem hpl420OK (v:ℕ)(lo:420≤v)(hi:v<440):(ha v).ok=true ∧ hpl420 v=hv v:=hlookup_auth 420 20 _ hCert420 v lo hi
abbrev hpl440 :=hlookup 440 hVal440
theorem hpl440OK (v:ℕ)(lo:440≤v)(hi:v<460):(ha v).ok=true ∧ hpl440 v=hv v:=hlookup_auth 440 20 _ hCert440 v lo hi
abbrev hpl460 :=hlookup 460 hVal460
theorem hpl460OK (v:ℕ)(lo:460≤v)(hi:v<480):(ha v).ok=true ∧ hpl460 v=hv v:=hlookup_auth 460 20 _ hCert460 v lo hi
def findHYG5 (v:ℕ):A344388.Fixed.Box:=(if v<440 then (if v<420 then hpl400 v else hpl420 v) else (if v<460 then hpl440 v else hpl460 v))
theorem findHYG5OK (v:ℕ)(lo:400≤v)(hi:v<480):(ha v).ok=true ∧ findHYG5 v=hv v:=by
 unfold findHYG5
 split
 · split
   · exact hpl400OK v (by omega) (by omega)
   · exact hpl420OK v (by omega) (by omega)
 · split
   · exact hpl440OK v (by omega) (by omega)
   · exact hpl460OK v (by omega) (by omega)
#print axioms findHYG5OK
end A344388.FineRun
