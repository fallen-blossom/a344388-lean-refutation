import FXHDig
import HYT30
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl2400 :=hlookup 2400 hVal2400
theorem hpl2400OK (v:ℕ)(lo:2400≤v)(hi:v<2420):(ha v).ok=true ∧ hpl2400 v=hv v:=hlookup_auth 2400 20 _ hCert2400 v lo hi
abbrev hpl2420 :=hlookup 2420 hVal2420
theorem hpl2420OK (v:ℕ)(lo:2420≤v)(hi:v<2440):(ha v).ok=true ∧ hpl2420 v=hv v:=hlookup_auth 2420 20 _ hCert2420 v lo hi
abbrev hpl2440 :=hlookup 2440 hVal2440
theorem hpl2440OK (v:ℕ)(lo:2440≤v)(hi:v<2460):(ha v).ok=true ∧ hpl2440 v=hv v:=hlookup_auth 2440 20 _ hCert2440 v lo hi
abbrev hpl2460 :=hlookup 2460 hVal2460
theorem hpl2460OK (v:ℕ)(lo:2460≤v)(hi:v<2480):(ha v).ok=true ∧ hpl2460 v=hv v:=hlookup_auth 2460 20 _ hCert2460 v lo hi
def findHYG30 (v:ℕ):A344388.Fixed.Box:=(if v<2440 then (if v<2420 then hpl2400 v else hpl2420 v) else (if v<2460 then hpl2440 v else hpl2460 v))
theorem findHYG30OK (v:ℕ)(lo:2400≤v)(hi:v<2480):(ha v).ok=true ∧ findHYG30 v=hv v:=by
 unfold findHYG30
 split
 · split
   · exact hpl2400OK v (by omega) (by omega)
   · exact hpl2420OK v (by omega) (by omega)
 · split
   · exact hpl2440OK v (by omega) (by omega)
   · exact hpl2460OK v (by omega) (by omega)
#print axioms findHYG30OK
end A344388.FineRun
