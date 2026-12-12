import FXHDig
import HYT59
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl4720 :=hlookup 4720 hVal4720
theorem hpl4720OK (v:ℕ)(lo:4720≤v)(hi:v<4740):(ha v).ok=true ∧ hpl4720 v=hv v:=hlookup_auth 4720 20 _ hCert4720 v lo hi
abbrev hpl4740 :=hlookup 4740 hVal4740
theorem hpl4740OK (v:ℕ)(lo:4740≤v)(hi:v<4760):(ha v).ok=true ∧ hpl4740 v=hv v:=hlookup_auth 4740 20 _ hCert4740 v lo hi
abbrev hpl4760 :=hlookup 4760 hVal4760
theorem hpl4760OK (v:ℕ)(lo:4760≤v)(hi:v<4780):(ha v).ok=true ∧ hpl4760 v=hv v:=hlookup_auth 4760 20 _ hCert4760 v lo hi
abbrev hpl4780 :=hlookup 4780 hVal4780
theorem hpl4780OK (v:ℕ)(lo:4780≤v)(hi:v<4800):(ha v).ok=true ∧ hpl4780 v=hv v:=hlookup_auth 4780 20 _ hCert4780 v lo hi
def findHYG59 (v:ℕ):A344388.Fixed.Box:=(if v<4760 then (if v<4740 then hpl4720 v else hpl4740 v) else (if v<4780 then hpl4760 v else hpl4780 v))
theorem findHYG59OK (v:ℕ)(lo:4720≤v)(hi:v<4800):(ha v).ok=true ∧ findHYG59 v=hv v:=by
 unfold findHYG59
 split
 · split
   · exact hpl4720OK v (by omega) (by omega)
   · exact hpl4740OK v (by omega) (by omega)
 · split
   · exact hpl4760OK v (by omega) (by omega)
   · exact hpl4780OK v (by omega) (by omega)
#print axioms findHYG59OK
end A344388.FineRun
