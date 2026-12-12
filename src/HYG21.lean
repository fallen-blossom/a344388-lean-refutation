import FXHDig
import HYT21
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl1680 :=hlookup 1680 hVal1680
theorem hpl1680OK (v:ℕ)(lo:1680≤v)(hi:v<1700):(ha v).ok=true ∧ hpl1680 v=hv v:=hlookup_auth 1680 20 _ hCert1680 v lo hi
abbrev hpl1700 :=hlookup 1700 hVal1700
theorem hpl1700OK (v:ℕ)(lo:1700≤v)(hi:v<1720):(ha v).ok=true ∧ hpl1700 v=hv v:=hlookup_auth 1700 20 _ hCert1700 v lo hi
abbrev hpl1720 :=hlookup 1720 hVal1720
theorem hpl1720OK (v:ℕ)(lo:1720≤v)(hi:v<1740):(ha v).ok=true ∧ hpl1720 v=hv v:=hlookup_auth 1720 20 _ hCert1720 v lo hi
abbrev hpl1740 :=hlookup 1740 hVal1740
theorem hpl1740OK (v:ℕ)(lo:1740≤v)(hi:v<1760):(ha v).ok=true ∧ hpl1740 v=hv v:=hlookup_auth 1740 20 _ hCert1740 v lo hi
def findHYG21 (v:ℕ):A344388.Fixed.Box:=(if v<1720 then (if v<1700 then hpl1680 v else hpl1700 v) else (if v<1740 then hpl1720 v else hpl1740 v))
theorem findHYG21OK (v:ℕ)(lo:1680≤v)(hi:v<1760):(ha v).ok=true ∧ findHYG21 v=hv v:=by
 unfold findHYG21
 split
 · split
   · exact hpl1680OK v (by omega) (by omega)
   · exact hpl1700OK v (by omega) (by omega)
 · split
   · exact hpl1720OK v (by omega) (by omega)
   · exact hpl1740OK v (by omega) (by omega)
#print axioms findHYG21OK
end A344388.FineRun
