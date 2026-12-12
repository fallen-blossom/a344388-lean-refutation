import FXHDig
import HYT17
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl1360 :=hlookup 1360 hVal1360
theorem hpl1360OK (v:ℕ)(lo:1360≤v)(hi:v<1380):(ha v).ok=true ∧ hpl1360 v=hv v:=hlookup_auth 1360 20 _ hCert1360 v lo hi
abbrev hpl1380 :=hlookup 1380 hVal1380
theorem hpl1380OK (v:ℕ)(lo:1380≤v)(hi:v<1400):(ha v).ok=true ∧ hpl1380 v=hv v:=hlookup_auth 1380 20 _ hCert1380 v lo hi
abbrev hpl1400 :=hlookup 1400 hVal1400
theorem hpl1400OK (v:ℕ)(lo:1400≤v)(hi:v<1420):(ha v).ok=true ∧ hpl1400 v=hv v:=hlookup_auth 1400 20 _ hCert1400 v lo hi
abbrev hpl1420 :=hlookup 1420 hVal1420
theorem hpl1420OK (v:ℕ)(lo:1420≤v)(hi:v<1440):(ha v).ok=true ∧ hpl1420 v=hv v:=hlookup_auth 1420 20 _ hCert1420 v lo hi
def findHYG17 (v:ℕ):A344388.Fixed.Box:=(if v<1400 then (if v<1380 then hpl1360 v else hpl1380 v) else (if v<1420 then hpl1400 v else hpl1420 v))
theorem findHYG17OK (v:ℕ)(lo:1360≤v)(hi:v<1440):(ha v).ok=true ∧ findHYG17 v=hv v:=by
 unfold findHYG17
 split
 · split
   · exact hpl1360OK v (by omega) (by omega)
   · exact hpl1380OK v (by omega) (by omega)
 · split
   · exact hpl1400OK v (by omega) (by omega)
   · exact hpl1420OK v (by omega) (by omega)
#print axioms findHYG17OK
end A344388.FineRun
