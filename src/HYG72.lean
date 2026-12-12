import FXHDig
import HYT72
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl5760 :=hlookup 5760 hVal5760
theorem hpl5760OK (v:ℕ)(lo:5760≤v)(hi:v<5780):(ha v).ok=true ∧ hpl5760 v=hv v:=hlookup_auth 5760 20 _ hCert5760 v lo hi
abbrev hpl5780 :=hlookup 5780 hVal5780
theorem hpl5780OK (v:ℕ)(lo:5780≤v)(hi:v<5800):(ha v).ok=true ∧ hpl5780 v=hv v:=hlookup_auth 5780 20 _ hCert5780 v lo hi
abbrev hpl5800 :=hlookup 5800 hVal5800
theorem hpl5800OK (v:ℕ)(lo:5800≤v)(hi:v<5820):(ha v).ok=true ∧ hpl5800 v=hv v:=hlookup_auth 5800 20 _ hCert5800 v lo hi
abbrev hpl5820 :=hlookup 5820 hVal5820
theorem hpl5820OK (v:ℕ)(lo:5820≤v)(hi:v<5840):(ha v).ok=true ∧ hpl5820 v=hv v:=hlookup_auth 5820 20 _ hCert5820 v lo hi
def findHYG72 (v:ℕ):A344388.Fixed.Box:=(if v<5800 then (if v<5780 then hpl5760 v else hpl5780 v) else (if v<5820 then hpl5800 v else hpl5820 v))
theorem findHYG72OK (v:ℕ)(lo:5760≤v)(hi:v<5840):(ha v).ok=true ∧ findHYG72 v=hv v:=by
 unfold findHYG72
 split
 · split
   · exact hpl5760OK v (by omega) (by omega)
   · exact hpl5780OK v (by omega) (by omega)
 · split
   · exact hpl5800OK v (by omega) (by omega)
   · exact hpl5820OK v (by omega) (by omega)
#print axioms findHYG72OK
end A344388.FineRun
