import FXHDig
import HYT14
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl1120 :=hlookup 1120 hVal1120
theorem hpl1120OK (v:ℕ)(lo:1120≤v)(hi:v<1140):(ha v).ok=true ∧ hpl1120 v=hv v:=hlookup_auth 1120 20 _ hCert1120 v lo hi
abbrev hpl1140 :=hlookup 1140 hVal1140
theorem hpl1140OK (v:ℕ)(lo:1140≤v)(hi:v<1160):(ha v).ok=true ∧ hpl1140 v=hv v:=hlookup_auth 1140 20 _ hCert1140 v lo hi
abbrev hpl1160 :=hlookup 1160 hVal1160
theorem hpl1160OK (v:ℕ)(lo:1160≤v)(hi:v<1180):(ha v).ok=true ∧ hpl1160 v=hv v:=hlookup_auth 1160 20 _ hCert1160 v lo hi
abbrev hpl1180 :=hlookup 1180 hVal1180
theorem hpl1180OK (v:ℕ)(lo:1180≤v)(hi:v<1200):(ha v).ok=true ∧ hpl1180 v=hv v:=hlookup_auth 1180 20 _ hCert1180 v lo hi
def findHYG14 (v:ℕ):A344388.Fixed.Box:=(if v<1160 then (if v<1140 then hpl1120 v else hpl1140 v) else (if v<1180 then hpl1160 v else hpl1180 v))
theorem findHYG14OK (v:ℕ)(lo:1120≤v)(hi:v<1200):(ha v).ok=true ∧ findHYG14 v=hv v:=by
 unfold findHYG14
 split
 · split
   · exact hpl1120OK v (by omega) (by omega)
   · exact hpl1140OK v (by omega) (by omega)
 · split
   · exact hpl1160OK v (by omega) (by omega)
   · exact hpl1180OK v (by omega) (by omega)
#print axioms findHYG14OK
end A344388.FineRun
