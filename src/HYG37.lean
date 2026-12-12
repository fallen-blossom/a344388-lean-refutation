import FXHDig
import HYT37
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl2960 :=hlookup 2960 hVal2960
theorem hpl2960OK (v:ℕ)(lo:2960≤v)(hi:v<2980):(ha v).ok=true ∧ hpl2960 v=hv v:=hlookup_auth 2960 20 _ hCert2960 v lo hi
abbrev hpl2980 :=hlookup 2980 hVal2980
theorem hpl2980OK (v:ℕ)(lo:2980≤v)(hi:v<3000):(ha v).ok=true ∧ hpl2980 v=hv v:=hlookup_auth 2980 20 _ hCert2980 v lo hi
abbrev hpl3000 :=hlookup 3000 hVal3000
theorem hpl3000OK (v:ℕ)(lo:3000≤v)(hi:v<3020):(ha v).ok=true ∧ hpl3000 v=hv v:=hlookup_auth 3000 20 _ hCert3000 v lo hi
abbrev hpl3020 :=hlookup 3020 hVal3020
theorem hpl3020OK (v:ℕ)(lo:3020≤v)(hi:v<3040):(ha v).ok=true ∧ hpl3020 v=hv v:=hlookup_auth 3020 20 _ hCert3020 v lo hi
def findHYG37 (v:ℕ):A344388.Fixed.Box:=(if v<3000 then (if v<2980 then hpl2960 v else hpl2980 v) else (if v<3020 then hpl3000 v else hpl3020 v))
theorem findHYG37OK (v:ℕ)(lo:2960≤v)(hi:v<3040):(ha v).ok=true ∧ findHYG37 v=hv v:=by
 unfold findHYG37
 split
 · split
   · exact hpl2960OK v (by omega) (by omega)
   · exact hpl2980OK v (by omega) (by omega)
 · split
   · exact hpl3000OK v (by omega) (by omega)
   · exact hpl3020OK v (by omega) (by omega)
#print axioms findHYG37OK
end A344388.FineRun
