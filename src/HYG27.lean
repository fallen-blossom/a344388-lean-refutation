import FXHDig
import HYT27
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl2160 :=hlookup 2160 hVal2160
theorem hpl2160OK (v:ℕ)(lo:2160≤v)(hi:v<2180):(ha v).ok=true ∧ hpl2160 v=hv v:=hlookup_auth 2160 20 _ hCert2160 v lo hi
abbrev hpl2180 :=hlookup 2180 hVal2180
theorem hpl2180OK (v:ℕ)(lo:2180≤v)(hi:v<2200):(ha v).ok=true ∧ hpl2180 v=hv v:=hlookup_auth 2180 20 _ hCert2180 v lo hi
abbrev hpl2200 :=hlookup 2200 hVal2200
theorem hpl2200OK (v:ℕ)(lo:2200≤v)(hi:v<2220):(ha v).ok=true ∧ hpl2200 v=hv v:=hlookup_auth 2200 20 _ hCert2200 v lo hi
abbrev hpl2220 :=hlookup 2220 hVal2220
theorem hpl2220OK (v:ℕ)(lo:2220≤v)(hi:v<2240):(ha v).ok=true ∧ hpl2220 v=hv v:=hlookup_auth 2220 20 _ hCert2220 v lo hi
def findHYG27 (v:ℕ):A344388.Fixed.Box:=(if v<2200 then (if v<2180 then hpl2160 v else hpl2180 v) else (if v<2220 then hpl2200 v else hpl2220 v))
theorem findHYG27OK (v:ℕ)(lo:2160≤v)(hi:v<2240):(ha v).ok=true ∧ findHYG27 v=hv v:=by
 unfold findHYG27
 split
 · split
   · exact hpl2160OK v (by omega) (by omega)
   · exact hpl2180OK v (by omega) (by omega)
 · split
   · exact hpl2200OK v (by omega) (by omega)
   · exact hpl2220OK v (by omega) (by omega)
#print axioms findHYG27OK
end A344388.FineRun
