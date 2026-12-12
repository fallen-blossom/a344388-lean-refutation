import FXHDig
import HYT67
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl5360 :=hlookup 5360 hVal5360
theorem hpl5360OK (v:ℕ)(lo:5360≤v)(hi:v<5380):(ha v).ok=true ∧ hpl5360 v=hv v:=hlookup_auth 5360 20 _ hCert5360 v lo hi
abbrev hpl5380 :=hlookup 5380 hVal5380
theorem hpl5380OK (v:ℕ)(lo:5380≤v)(hi:v<5400):(ha v).ok=true ∧ hpl5380 v=hv v:=hlookup_auth 5380 20 _ hCert5380 v lo hi
abbrev hpl5400 :=hlookup 5400 hVal5400
theorem hpl5400OK (v:ℕ)(lo:5400≤v)(hi:v<5420):(ha v).ok=true ∧ hpl5400 v=hv v:=hlookup_auth 5400 20 _ hCert5400 v lo hi
abbrev hpl5420 :=hlookup 5420 hVal5420
theorem hpl5420OK (v:ℕ)(lo:5420≤v)(hi:v<5440):(ha v).ok=true ∧ hpl5420 v=hv v:=hlookup_auth 5420 20 _ hCert5420 v lo hi
def findHYG67 (v:ℕ):A344388.Fixed.Box:=(if v<5400 then (if v<5380 then hpl5360 v else hpl5380 v) else (if v<5420 then hpl5400 v else hpl5420 v))
theorem findHYG67OK (v:ℕ)(lo:5360≤v)(hi:v<5440):(ha v).ok=true ∧ findHYG67 v=hv v:=by
 unfold findHYG67
 split
 · split
   · exact hpl5360OK v (by omega) (by omega)
   · exact hpl5380OK v (by omega) (by omega)
 · split
   · exact hpl5400OK v (by omega) (by omega)
   · exact hpl5420OK v (by omega) (by omega)
#print axioms findHYG67OK
end A344388.FineRun
