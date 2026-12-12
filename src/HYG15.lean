import FXHDig
import HYT15
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl1200 :=hlookup 1200 hVal1200
theorem hpl1200OK (v:ℕ)(lo:1200≤v)(hi:v<1220):(ha v).ok=true ∧ hpl1200 v=hv v:=hlookup_auth 1200 20 _ hCert1200 v lo hi
abbrev hpl1220 :=hlookup 1220 hVal1220
theorem hpl1220OK (v:ℕ)(lo:1220≤v)(hi:v<1240):(ha v).ok=true ∧ hpl1220 v=hv v:=hlookup_auth 1220 20 _ hCert1220 v lo hi
abbrev hpl1240 :=hlookup 1240 hVal1240
theorem hpl1240OK (v:ℕ)(lo:1240≤v)(hi:v<1260):(ha v).ok=true ∧ hpl1240 v=hv v:=hlookup_auth 1240 20 _ hCert1240 v lo hi
abbrev hpl1260 :=hlookup 1260 hVal1260
theorem hpl1260OK (v:ℕ)(lo:1260≤v)(hi:v<1280):(ha v).ok=true ∧ hpl1260 v=hv v:=hlookup_auth 1260 20 _ hCert1260 v lo hi
def findHYG15 (v:ℕ):A344388.Fixed.Box:=(if v<1240 then (if v<1220 then hpl1200 v else hpl1220 v) else (if v<1260 then hpl1240 v else hpl1260 v))
theorem findHYG15OK (v:ℕ)(lo:1200≤v)(hi:v<1280):(ha v).ok=true ∧ findHYG15 v=hv v:=by
 unfold findHYG15
 split
 · split
   · exact hpl1200OK v (by omega) (by omega)
   · exact hpl1220OK v (by omega) (by omega)
 · split
   · exact hpl1240OK v (by omega) (by omega)
   · exact hpl1260OK v (by omega) (by omega)
#print axioms findHYG15OK
end A344388.FineRun
