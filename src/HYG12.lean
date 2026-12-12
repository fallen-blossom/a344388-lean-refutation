import FXHDig
import HYT12
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl960 :=hlookup 960 hVal960
theorem hpl960OK (v:ℕ)(lo:960≤v)(hi:v<980):(ha v).ok=true ∧ hpl960 v=hv v:=hlookup_auth 960 20 _ hCert960 v lo hi
abbrev hpl980 :=hlookup 980 hVal980
theorem hpl980OK (v:ℕ)(lo:980≤v)(hi:v<1000):(ha v).ok=true ∧ hpl980 v=hv v:=hlookup_auth 980 20 _ hCert980 v lo hi
abbrev hpl1000 :=hlookup 1000 hVal1000
theorem hpl1000OK (v:ℕ)(lo:1000≤v)(hi:v<1020):(ha v).ok=true ∧ hpl1000 v=hv v:=hlookup_auth 1000 20 _ hCert1000 v lo hi
abbrev hpl1020 :=hlookup 1020 hVal1020
theorem hpl1020OK (v:ℕ)(lo:1020≤v)(hi:v<1040):(ha v).ok=true ∧ hpl1020 v=hv v:=hlookup_auth 1020 20 _ hCert1020 v lo hi
def findHYG12 (v:ℕ):A344388.Fixed.Box:=(if v<1000 then (if v<980 then hpl960 v else hpl980 v) else (if v<1020 then hpl1000 v else hpl1020 v))
theorem findHYG12OK (v:ℕ)(lo:960≤v)(hi:v<1040):(ha v).ok=true ∧ findHYG12 v=hv v:=by
 unfold findHYG12
 split
 · split
   · exact hpl960OK v (by omega) (by omega)
   · exact hpl980OK v (by omega) (by omega)
 · split
   · exact hpl1000OK v (by omega) (by omega)
   · exact hpl1020OK v (by omega) (by omega)
#print axioms findHYG12OK
end A344388.FineRun
