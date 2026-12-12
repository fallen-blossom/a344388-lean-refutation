import FXHDig
import HYT29
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl2320 :=hlookup 2320 hVal2320
theorem hpl2320OK (v:ℕ)(lo:2320≤v)(hi:v<2340):(ha v).ok=true ∧ hpl2320 v=hv v:=hlookup_auth 2320 20 _ hCert2320 v lo hi
abbrev hpl2340 :=hlookup 2340 hVal2340
theorem hpl2340OK (v:ℕ)(lo:2340≤v)(hi:v<2360):(ha v).ok=true ∧ hpl2340 v=hv v:=hlookup_auth 2340 20 _ hCert2340 v lo hi
abbrev hpl2360 :=hlookup 2360 hVal2360
theorem hpl2360OK (v:ℕ)(lo:2360≤v)(hi:v<2380):(ha v).ok=true ∧ hpl2360 v=hv v:=hlookup_auth 2360 20 _ hCert2360 v lo hi
abbrev hpl2380 :=hlookup 2380 hVal2380
theorem hpl2380OK (v:ℕ)(lo:2380≤v)(hi:v<2400):(ha v).ok=true ∧ hpl2380 v=hv v:=hlookup_auth 2380 20 _ hCert2380 v lo hi
def findHYG29 (v:ℕ):A344388.Fixed.Box:=(if v<2360 then (if v<2340 then hpl2320 v else hpl2340 v) else (if v<2380 then hpl2360 v else hpl2380 v))
theorem findHYG29OK (v:ℕ)(lo:2320≤v)(hi:v<2400):(ha v).ok=true ∧ findHYG29 v=hv v:=by
 unfold findHYG29
 split
 · split
   · exact hpl2320OK v (by omega) (by omega)
   · exact hpl2340OK v (by omega) (by omega)
 · split
   · exact hpl2360OK v (by omega) (by omega)
   · exact hpl2380OK v (by omega) (by omega)
#print axioms findHYG29OK
end A344388.FineRun
