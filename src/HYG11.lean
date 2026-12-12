import FXHDig
import HYT11
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl880 :=hlookup 880 hVal880
theorem hpl880OK (v:ℕ)(lo:880≤v)(hi:v<900):(ha v).ok=true ∧ hpl880 v=hv v:=hlookup_auth 880 20 _ hCert880 v lo hi
abbrev hpl900 :=hlookup 900 hVal900
theorem hpl900OK (v:ℕ)(lo:900≤v)(hi:v<920):(ha v).ok=true ∧ hpl900 v=hv v:=hlookup_auth 900 20 _ hCert900 v lo hi
abbrev hpl920 :=hlookup 920 hVal920
theorem hpl920OK (v:ℕ)(lo:920≤v)(hi:v<940):(ha v).ok=true ∧ hpl920 v=hv v:=hlookup_auth 920 20 _ hCert920 v lo hi
abbrev hpl940 :=hlookup 940 hVal940
theorem hpl940OK (v:ℕ)(lo:940≤v)(hi:v<960):(ha v).ok=true ∧ hpl940 v=hv v:=hlookup_auth 940 20 _ hCert940 v lo hi
def findHYG11 (v:ℕ):A344388.Fixed.Box:=(if v<920 then (if v<900 then hpl880 v else hpl900 v) else (if v<940 then hpl920 v else hpl940 v))
theorem findHYG11OK (v:ℕ)(lo:880≤v)(hi:v<960):(ha v).ok=true ∧ findHYG11 v=hv v:=by
 unfold findHYG11
 split
 · split
   · exact hpl880OK v (by omega) (by omega)
   · exact hpl900OK v (by omega) (by omega)
 · split
   · exact hpl920OK v (by omega) (by omega)
   · exact hpl940OK v (by omega) (by omega)
#print axioms findHYG11OK
end A344388.FineRun
