import FXHDig
import HYT74
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl5920 :=hlookup 5920 hVal5920
theorem hpl5920OK (v:ℕ)(lo:5920≤v)(hi:v<5940):(ha v).ok=true ∧ hpl5920 v=hv v:=hlookup_auth 5920 20 _ hCert5920 v lo hi
abbrev hpl5940 :=hlookup 5940 hVal5940
theorem hpl5940OK (v:ℕ)(lo:5940≤v)(hi:v<5960):(ha v).ok=true ∧ hpl5940 v=hv v:=hlookup_auth 5940 20 _ hCert5940 v lo hi
abbrev hpl5960 :=hlookup 5960 hVal5960
theorem hpl5960OK (v:ℕ)(lo:5960≤v)(hi:v<5980):(ha v).ok=true ∧ hpl5960 v=hv v:=hlookup_auth 5960 20 _ hCert5960 v lo hi
abbrev hpl5980 :=hlookup 5980 hVal5980
theorem hpl5980OK (v:ℕ)(lo:5980≤v)(hi:v<5981):(ha v).ok=true ∧ hpl5980 v=hv v:=hlookup_auth 5980 1 _ hCert5980 v lo hi
def findHYG74 (v:ℕ):A344388.Fixed.Box:=(if v<5960 then (if v<5940 then hpl5920 v else hpl5940 v) else (if v<5980 then hpl5960 v else hpl5980 v))
theorem findHYG74OK (v:ℕ)(lo:5920≤v)(hi:v<5981):(ha v).ok=true ∧ findHYG74 v=hv v:=by
 unfold findHYG74
 split
 · split
   · exact hpl5920OK v (by omega) (by omega)
   · exact hpl5940OK v (by omega) (by omega)
 · split
   · exact hpl5960OK v (by omega) (by omega)
   · exact hpl5980OK v (by omega) (by omega)
#print axioms findHYG74OK
end A344388.FineRun
