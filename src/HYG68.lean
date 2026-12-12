import FXHDig
import HYT68
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl5440 :=hlookup 5440 hVal5440
theorem hpl5440OK (v:ℕ)(lo:5440≤v)(hi:v<5460):(ha v).ok=true ∧ hpl5440 v=hv v:=hlookup_auth 5440 20 _ hCert5440 v lo hi
abbrev hpl5460 :=hlookup 5460 hVal5460
theorem hpl5460OK (v:ℕ)(lo:5460≤v)(hi:v<5480):(ha v).ok=true ∧ hpl5460 v=hv v:=hlookup_auth 5460 20 _ hCert5460 v lo hi
abbrev hpl5480 :=hlookup 5480 hVal5480
theorem hpl5480OK (v:ℕ)(lo:5480≤v)(hi:v<5500):(ha v).ok=true ∧ hpl5480 v=hv v:=hlookup_auth 5480 20 _ hCert5480 v lo hi
abbrev hpl5500 :=hlookup 5500 hVal5500
theorem hpl5500OK (v:ℕ)(lo:5500≤v)(hi:v<5520):(ha v).ok=true ∧ hpl5500 v=hv v:=hlookup_auth 5500 20 _ hCert5500 v lo hi
def findHYG68 (v:ℕ):A344388.Fixed.Box:=(if v<5480 then (if v<5460 then hpl5440 v else hpl5460 v) else (if v<5500 then hpl5480 v else hpl5500 v))
theorem findHYG68OK (v:ℕ)(lo:5440≤v)(hi:v<5520):(ha v).ok=true ∧ findHYG68 v=hv v:=by
 unfold findHYG68
 split
 · split
   · exact hpl5440OK v (by omega) (by omega)
   · exact hpl5460OK v (by omega) (by omega)
 · split
   · exact hpl5480OK v (by omega) (by omega)
   · exact hpl5500OK v (by omega) (by omega)
#print axioms findHYG68OK
end A344388.FineRun
