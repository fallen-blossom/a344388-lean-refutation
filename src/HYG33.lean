import FXHDig
import HYT33
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl2640 :=hlookup 2640 hVal2640
theorem hpl2640OK (v:ℕ)(lo:2640≤v)(hi:v<2660):(ha v).ok=true ∧ hpl2640 v=hv v:=hlookup_auth 2640 20 _ hCert2640 v lo hi
abbrev hpl2660 :=hlookup 2660 hVal2660
theorem hpl2660OK (v:ℕ)(lo:2660≤v)(hi:v<2680):(ha v).ok=true ∧ hpl2660 v=hv v:=hlookup_auth 2660 20 _ hCert2660 v lo hi
abbrev hpl2680 :=hlookup 2680 hVal2680
theorem hpl2680OK (v:ℕ)(lo:2680≤v)(hi:v<2700):(ha v).ok=true ∧ hpl2680 v=hv v:=hlookup_auth 2680 20 _ hCert2680 v lo hi
abbrev hpl2700 :=hlookup 2700 hVal2700
theorem hpl2700OK (v:ℕ)(lo:2700≤v)(hi:v<2720):(ha v).ok=true ∧ hpl2700 v=hv v:=hlookup_auth 2700 20 _ hCert2700 v lo hi
def findHYG33 (v:ℕ):A344388.Fixed.Box:=(if v<2680 then (if v<2660 then hpl2640 v else hpl2660 v) else (if v<2700 then hpl2680 v else hpl2700 v))
theorem findHYG33OK (v:ℕ)(lo:2640≤v)(hi:v<2720):(ha v).ok=true ∧ findHYG33 v=hv v:=by
 unfold findHYG33
 split
 · split
   · exact hpl2640OK v (by omega) (by omega)
   · exact hpl2660OK v (by omega) (by omega)
 · split
   · exact hpl2680OK v (by omega) (by omega)
   · exact hpl2700OK v (by omega) (by omega)
#print axioms findHYG33OK
end A344388.FineRun
