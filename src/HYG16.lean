import FXHDig
import HYT16
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl1280 :=hlookup 1280 hVal1280
theorem hpl1280OK (v:ℕ)(lo:1280≤v)(hi:v<1300):(ha v).ok=true ∧ hpl1280 v=hv v:=hlookup_auth 1280 20 _ hCert1280 v lo hi
abbrev hpl1300 :=hlookup 1300 hVal1300
theorem hpl1300OK (v:ℕ)(lo:1300≤v)(hi:v<1320):(ha v).ok=true ∧ hpl1300 v=hv v:=hlookup_auth 1300 20 _ hCert1300 v lo hi
abbrev hpl1320 :=hlookup 1320 hVal1320
theorem hpl1320OK (v:ℕ)(lo:1320≤v)(hi:v<1340):(ha v).ok=true ∧ hpl1320 v=hv v:=hlookup_auth 1320 20 _ hCert1320 v lo hi
abbrev hpl1340 :=hlookup 1340 hVal1340
theorem hpl1340OK (v:ℕ)(lo:1340≤v)(hi:v<1360):(ha v).ok=true ∧ hpl1340 v=hv v:=hlookup_auth 1340 20 _ hCert1340 v lo hi
def findHYG16 (v:ℕ):A344388.Fixed.Box:=(if v<1320 then (if v<1300 then hpl1280 v else hpl1300 v) else (if v<1340 then hpl1320 v else hpl1340 v))
theorem findHYG16OK (v:ℕ)(lo:1280≤v)(hi:v<1360):(ha v).ok=true ∧ findHYG16 v=hv v:=by
 unfold findHYG16
 split
 · split
   · exact hpl1280OK v (by omega) (by omega)
   · exact hpl1300OK v (by omega) (by omega)
 · split
   · exact hpl1320OK v (by omega) (by omega)
   · exact hpl1340OK v (by omega) (by omega)
#print axioms findHYG16OK
end A344388.FineRun
