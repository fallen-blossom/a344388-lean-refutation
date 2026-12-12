import FXHDig
import HYT55
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl4400 :=hlookup 4400 hVal4400
theorem hpl4400OK (v:ℕ)(lo:4400≤v)(hi:v<4420):(ha v).ok=true ∧ hpl4400 v=hv v:=hlookup_auth 4400 20 _ hCert4400 v lo hi
abbrev hpl4420 :=hlookup 4420 hVal4420
theorem hpl4420OK (v:ℕ)(lo:4420≤v)(hi:v<4440):(ha v).ok=true ∧ hpl4420 v=hv v:=hlookup_auth 4420 20 _ hCert4420 v lo hi
abbrev hpl4440 :=hlookup 4440 hVal4440
theorem hpl4440OK (v:ℕ)(lo:4440≤v)(hi:v<4460):(ha v).ok=true ∧ hpl4440 v=hv v:=hlookup_auth 4440 20 _ hCert4440 v lo hi
abbrev hpl4460 :=hlookup 4460 hVal4460
theorem hpl4460OK (v:ℕ)(lo:4460≤v)(hi:v<4480):(ha v).ok=true ∧ hpl4460 v=hv v:=hlookup_auth 4460 20 _ hCert4460 v lo hi
def findHYG55 (v:ℕ):A344388.Fixed.Box:=(if v<4440 then (if v<4420 then hpl4400 v else hpl4420 v) else (if v<4460 then hpl4440 v else hpl4460 v))
theorem findHYG55OK (v:ℕ)(lo:4400≤v)(hi:v<4480):(ha v).ok=true ∧ findHYG55 v=hv v:=by
 unfold findHYG55
 split
 · split
   · exact hpl4400OK v (by omega) (by omega)
   · exact hpl4420OK v (by omega) (by omega)
 · split
   · exact hpl4440OK v (by omega) (by omega)
   · exact hpl4460OK v (by omega) (by omega)
#print axioms findHYG55OK
end A344388.FineRun
