import FXHDig
import HYT62
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl4960 :=hlookup 4960 hVal4960
theorem hpl4960OK (v:ℕ)(lo:4960≤v)(hi:v<4980):(ha v).ok=true ∧ hpl4960 v=hv v:=hlookup_auth 4960 20 _ hCert4960 v lo hi
abbrev hpl4980 :=hlookup 4980 hVal4980
theorem hpl4980OK (v:ℕ)(lo:4980≤v)(hi:v<5000):(ha v).ok=true ∧ hpl4980 v=hv v:=hlookup_auth 4980 20 _ hCert4980 v lo hi
abbrev hpl5000 :=hlookup 5000 hVal5000
theorem hpl5000OK (v:ℕ)(lo:5000≤v)(hi:v<5020):(ha v).ok=true ∧ hpl5000 v=hv v:=hlookup_auth 5000 20 _ hCert5000 v lo hi
abbrev hpl5020 :=hlookup 5020 hVal5020
theorem hpl5020OK (v:ℕ)(lo:5020≤v)(hi:v<5040):(ha v).ok=true ∧ hpl5020 v=hv v:=hlookup_auth 5020 20 _ hCert5020 v lo hi
def findHYG62 (v:ℕ):A344388.Fixed.Box:=(if v<5000 then (if v<4980 then hpl4960 v else hpl4980 v) else (if v<5020 then hpl5000 v else hpl5020 v))
theorem findHYG62OK (v:ℕ)(lo:4960≤v)(hi:v<5040):(ha v).ok=true ∧ findHYG62 v=hv v:=by
 unfold findHYG62
 split
 · split
   · exact hpl4960OK v (by omega) (by omega)
   · exact hpl4980OK v (by omega) (by omega)
 · split
   · exact hpl5000OK v (by omega) (by omega)
   · exact hpl5020OK v (by omega) (by omega)
#print axioms findHYG62OK
end A344388.FineRun
