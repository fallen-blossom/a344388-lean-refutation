import FXHDig
import HYT9
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl720 :=hlookup 720 hVal720
theorem hpl720OK (v:ℕ)(lo:720≤v)(hi:v<740):(ha v).ok=true ∧ hpl720 v=hv v:=hlookup_auth 720 20 _ hCert720 v lo hi
abbrev hpl740 :=hlookup 740 hVal740
theorem hpl740OK (v:ℕ)(lo:740≤v)(hi:v<760):(ha v).ok=true ∧ hpl740 v=hv v:=hlookup_auth 740 20 _ hCert740 v lo hi
abbrev hpl760 :=hlookup 760 hVal760
theorem hpl760OK (v:ℕ)(lo:760≤v)(hi:v<780):(ha v).ok=true ∧ hpl760 v=hv v:=hlookup_auth 760 20 _ hCert760 v lo hi
abbrev hpl780 :=hlookup 780 hVal780
theorem hpl780OK (v:ℕ)(lo:780≤v)(hi:v<800):(ha v).ok=true ∧ hpl780 v=hv v:=hlookup_auth 780 20 _ hCert780 v lo hi
def findHYG9 (v:ℕ):A344388.Fixed.Box:=(if v<760 then (if v<740 then hpl720 v else hpl740 v) else (if v<780 then hpl760 v else hpl780 v))
theorem findHYG9OK (v:ℕ)(lo:720≤v)(hi:v<800):(ha v).ok=true ∧ findHYG9 v=hv v:=by
 unfold findHYG9
 split
 · split
   · exact hpl720OK v (by omega) (by omega)
   · exact hpl740OK v (by omega) (by omega)
 · split
   · exact hpl760OK v (by omega) (by omega)
   · exact hpl780OK v (by omega) (by omega)
#print axioms findHYG9OK
end A344388.FineRun
