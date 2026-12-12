import FXHDig
import HYT25
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl2000 :=hlookup 2000 hVal2000
theorem hpl2000OK (v:ℕ)(lo:2000≤v)(hi:v<2020):(ha v).ok=true ∧ hpl2000 v=hv v:=hlookup_auth 2000 20 _ hCert2000 v lo hi
abbrev hpl2020 :=hlookup 2020 hVal2020
theorem hpl2020OK (v:ℕ)(lo:2020≤v)(hi:v<2040):(ha v).ok=true ∧ hpl2020 v=hv v:=hlookup_auth 2020 20 _ hCert2020 v lo hi
abbrev hpl2040 :=hlookup 2040 hVal2040
theorem hpl2040OK (v:ℕ)(lo:2040≤v)(hi:v<2060):(ha v).ok=true ∧ hpl2040 v=hv v:=hlookup_auth 2040 20 _ hCert2040 v lo hi
abbrev hpl2060 :=hlookup 2060 hVal2060
theorem hpl2060OK (v:ℕ)(lo:2060≤v)(hi:v<2080):(ha v).ok=true ∧ hpl2060 v=hv v:=hlookup_auth 2060 20 _ hCert2060 v lo hi
def findHYG25 (v:ℕ):A344388.Fixed.Box:=(if v<2040 then (if v<2020 then hpl2000 v else hpl2020 v) else (if v<2060 then hpl2040 v else hpl2060 v))
theorem findHYG25OK (v:ℕ)(lo:2000≤v)(hi:v<2080):(ha v).ok=true ∧ findHYG25 v=hv v:=by
 unfold findHYG25
 split
 · split
   · exact hpl2000OK v (by omega) (by omega)
   · exact hpl2020OK v (by omega) (by omega)
 · split
   · exact hpl2040OK v (by omega) (by omega)
   · exact hpl2060OK v (by omega) (by omega)
#print axioms findHYG25OK
end A344388.FineRun
