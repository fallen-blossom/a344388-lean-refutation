import FXHDig
import HYT50
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl4000 :=hlookup 4000 hVal4000
theorem hpl4000OK (v:ℕ)(lo:4000≤v)(hi:v<4020):(ha v).ok=true ∧ hpl4000 v=hv v:=hlookup_auth 4000 20 _ hCert4000 v lo hi
abbrev hpl4020 :=hlookup 4020 hVal4020
theorem hpl4020OK (v:ℕ)(lo:4020≤v)(hi:v<4040):(ha v).ok=true ∧ hpl4020 v=hv v:=hlookup_auth 4020 20 _ hCert4020 v lo hi
abbrev hpl4040 :=hlookup 4040 hVal4040
theorem hpl4040OK (v:ℕ)(lo:4040≤v)(hi:v<4060):(ha v).ok=true ∧ hpl4040 v=hv v:=hlookup_auth 4040 20 _ hCert4040 v lo hi
abbrev hpl4060 :=hlookup 4060 hVal4060
theorem hpl4060OK (v:ℕ)(lo:4060≤v)(hi:v<4080):(ha v).ok=true ∧ hpl4060 v=hv v:=hlookup_auth 4060 20 _ hCert4060 v lo hi
def findHYG50 (v:ℕ):A344388.Fixed.Box:=(if v<4040 then (if v<4020 then hpl4000 v else hpl4020 v) else (if v<4060 then hpl4040 v else hpl4060 v))
theorem findHYG50OK (v:ℕ)(lo:4000≤v)(hi:v<4080):(ha v).ok=true ∧ findHYG50 v=hv v:=by
 unfold findHYG50
 split
 · split
   · exact hpl4000OK v (by omega) (by omega)
   · exact hpl4020OK v (by omega) (by omega)
 · split
   · exact hpl4040OK v (by omega) (by omega)
   · exact hpl4060OK v (by omega) (by omega)
#print axioms findHYG50OK
end A344388.FineRun
