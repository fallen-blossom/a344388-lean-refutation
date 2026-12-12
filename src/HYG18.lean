import FXHDig
import HYT18
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl1440 :=hlookup 1440 hVal1440
theorem hpl1440OK (v:ℕ)(lo:1440≤v)(hi:v<1460):(ha v).ok=true ∧ hpl1440 v=hv v:=hlookup_auth 1440 20 _ hCert1440 v lo hi
abbrev hpl1460 :=hlookup 1460 hVal1460
theorem hpl1460OK (v:ℕ)(lo:1460≤v)(hi:v<1480):(ha v).ok=true ∧ hpl1460 v=hv v:=hlookup_auth 1460 20 _ hCert1460 v lo hi
abbrev hpl1480 :=hlookup 1480 hVal1480
theorem hpl1480OK (v:ℕ)(lo:1480≤v)(hi:v<1500):(ha v).ok=true ∧ hpl1480 v=hv v:=hlookup_auth 1480 20 _ hCert1480 v lo hi
abbrev hpl1500 :=hlookup 1500 hVal1500
theorem hpl1500OK (v:ℕ)(lo:1500≤v)(hi:v<1520):(ha v).ok=true ∧ hpl1500 v=hv v:=hlookup_auth 1500 20 _ hCert1500 v lo hi
def findHYG18 (v:ℕ):A344388.Fixed.Box:=(if v<1480 then (if v<1460 then hpl1440 v else hpl1460 v) else (if v<1500 then hpl1480 v else hpl1500 v))
theorem findHYG18OK (v:ℕ)(lo:1440≤v)(hi:v<1520):(ha v).ok=true ∧ findHYG18 v=hv v:=by
 unfold findHYG18
 split
 · split
   · exact hpl1440OK v (by omega) (by omega)
   · exact hpl1460OK v (by omega) (by omega)
 · split
   · exact hpl1480OK v (by omega) (by omega)
   · exact hpl1500OK v (by omega) (by omega)
#print axioms findHYG18OK
end A344388.FineRun
