import FXHDig
import HYT71
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl5680 :=hlookup 5680 hVal5680
theorem hpl5680OK (v:ℕ)(lo:5680≤v)(hi:v<5700):(ha v).ok=true ∧ hpl5680 v=hv v:=hlookup_auth 5680 20 _ hCert5680 v lo hi
abbrev hpl5700 :=hlookup 5700 hVal5700
theorem hpl5700OK (v:ℕ)(lo:5700≤v)(hi:v<5720):(ha v).ok=true ∧ hpl5700 v=hv v:=hlookup_auth 5700 20 _ hCert5700 v lo hi
abbrev hpl5720 :=hlookup 5720 hVal5720
theorem hpl5720OK (v:ℕ)(lo:5720≤v)(hi:v<5740):(ha v).ok=true ∧ hpl5720 v=hv v:=hlookup_auth 5720 20 _ hCert5720 v lo hi
abbrev hpl5740 :=hlookup 5740 hVal5740
theorem hpl5740OK (v:ℕ)(lo:5740≤v)(hi:v<5760):(ha v).ok=true ∧ hpl5740 v=hv v:=hlookup_auth 5740 20 _ hCert5740 v lo hi
def findHYG71 (v:ℕ):A344388.Fixed.Box:=(if v<5720 then (if v<5700 then hpl5680 v else hpl5700 v) else (if v<5740 then hpl5720 v else hpl5740 v))
theorem findHYG71OK (v:ℕ)(lo:5680≤v)(hi:v<5760):(ha v).ok=true ∧ findHYG71 v=hv v:=by
 unfold findHYG71
 split
 · split
   · exact hpl5680OK v (by omega) (by omega)
   · exact hpl5700OK v (by omega) (by omega)
 · split
   · exact hpl5720OK v (by omega) (by omega)
   · exact hpl5740OK v (by omega) (by omega)
#print axioms findHYG71OK
end A344388.FineRun
