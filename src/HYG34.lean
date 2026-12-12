import FXHDig
import HYT34
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl2720 :=hlookup 2720 hVal2720
theorem hpl2720OK (v:ℕ)(lo:2720≤v)(hi:v<2740):(ha v).ok=true ∧ hpl2720 v=hv v:=hlookup_auth 2720 20 _ hCert2720 v lo hi
abbrev hpl2740 :=hlookup 2740 hVal2740
theorem hpl2740OK (v:ℕ)(lo:2740≤v)(hi:v<2760):(ha v).ok=true ∧ hpl2740 v=hv v:=hlookup_auth 2740 20 _ hCert2740 v lo hi
abbrev hpl2760 :=hlookup 2760 hVal2760
theorem hpl2760OK (v:ℕ)(lo:2760≤v)(hi:v<2780):(ha v).ok=true ∧ hpl2760 v=hv v:=hlookup_auth 2760 20 _ hCert2760 v lo hi
abbrev hpl2780 :=hlookup 2780 hVal2780
theorem hpl2780OK (v:ℕ)(lo:2780≤v)(hi:v<2800):(ha v).ok=true ∧ hpl2780 v=hv v:=hlookup_auth 2780 20 _ hCert2780 v lo hi
def findHYG34 (v:ℕ):A344388.Fixed.Box:=(if v<2760 then (if v<2740 then hpl2720 v else hpl2740 v) else (if v<2780 then hpl2760 v else hpl2780 v))
theorem findHYG34OK (v:ℕ)(lo:2720≤v)(hi:v<2800):(ha v).ok=true ∧ findHYG34 v=hv v:=by
 unfold findHYG34
 split
 · split
   · exact hpl2720OK v (by omega) (by omega)
   · exact hpl2740OK v (by omega) (by omega)
 · split
   · exact hpl2760OK v (by omega) (by omega)
   · exact hpl2780OK v (by omega) (by omega)
#print axioms findHYG34OK
end A344388.FineRun
