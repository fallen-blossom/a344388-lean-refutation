import FXHDig
import HYT26
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl2080 :=hlookup 2080 hVal2080
theorem hpl2080OK (v:ℕ)(lo:2080≤v)(hi:v<2100):(ha v).ok=true ∧ hpl2080 v=hv v:=hlookup_auth 2080 20 _ hCert2080 v lo hi
abbrev hpl2100 :=hlookup 2100 hVal2100
theorem hpl2100OK (v:ℕ)(lo:2100≤v)(hi:v<2120):(ha v).ok=true ∧ hpl2100 v=hv v:=hlookup_auth 2100 20 _ hCert2100 v lo hi
abbrev hpl2120 :=hlookup 2120 hVal2120
theorem hpl2120OK (v:ℕ)(lo:2120≤v)(hi:v<2140):(ha v).ok=true ∧ hpl2120 v=hv v:=hlookup_auth 2120 20 _ hCert2120 v lo hi
abbrev hpl2140 :=hlookup 2140 hVal2140
theorem hpl2140OK (v:ℕ)(lo:2140≤v)(hi:v<2160):(ha v).ok=true ∧ hpl2140 v=hv v:=hlookup_auth 2140 20 _ hCert2140 v lo hi
def findHYG26 (v:ℕ):A344388.Fixed.Box:=(if v<2120 then (if v<2100 then hpl2080 v else hpl2100 v) else (if v<2140 then hpl2120 v else hpl2140 v))
theorem findHYG26OK (v:ℕ)(lo:2080≤v)(hi:v<2160):(ha v).ok=true ∧ findHYG26 v=hv v:=by
 unfold findHYG26
 split
 · split
   · exact hpl2080OK v (by omega) (by omega)
   · exact hpl2100OK v (by omega) (by omega)
 · split
   · exact hpl2120OK v (by omega) (by omega)
   · exact hpl2140OK v (by omega) (by omega)
#print axioms findHYG26OK
end A344388.FineRun
