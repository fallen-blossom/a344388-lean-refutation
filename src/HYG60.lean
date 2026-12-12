import FXHDig
import HYT60
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl4800 :=hlookup 4800 hVal4800
theorem hpl4800OK (v:ℕ)(lo:4800≤v)(hi:v<4820):(ha v).ok=true ∧ hpl4800 v=hv v:=hlookup_auth 4800 20 _ hCert4800 v lo hi
abbrev hpl4820 :=hlookup 4820 hVal4820
theorem hpl4820OK (v:ℕ)(lo:4820≤v)(hi:v<4840):(ha v).ok=true ∧ hpl4820 v=hv v:=hlookup_auth 4820 20 _ hCert4820 v lo hi
abbrev hpl4840 :=hlookup 4840 hVal4840
theorem hpl4840OK (v:ℕ)(lo:4840≤v)(hi:v<4860):(ha v).ok=true ∧ hpl4840 v=hv v:=hlookup_auth 4840 20 _ hCert4840 v lo hi
abbrev hpl4860 :=hlookup 4860 hVal4860
theorem hpl4860OK (v:ℕ)(lo:4860≤v)(hi:v<4880):(ha v).ok=true ∧ hpl4860 v=hv v:=hlookup_auth 4860 20 _ hCert4860 v lo hi
def findHYG60 (v:ℕ):A344388.Fixed.Box:=(if v<4840 then (if v<4820 then hpl4800 v else hpl4820 v) else (if v<4860 then hpl4840 v else hpl4860 v))
theorem findHYG60OK (v:ℕ)(lo:4800≤v)(hi:v<4880):(ha v).ok=true ∧ findHYG60 v=hv v:=by
 unfold findHYG60
 split
 · split
   · exact hpl4800OK v (by omega) (by omega)
   · exact hpl4820OK v (by omega) (by omega)
 · split
   · exact hpl4840OK v (by omega) (by omega)
   · exact hpl4860OK v (by omega) (by omega)
#print axioms findHYG60OK
end A344388.FineRun
