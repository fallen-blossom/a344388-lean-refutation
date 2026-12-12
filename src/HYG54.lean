import FXHDig
import HYT54
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl4320 :=hlookup 4320 hVal4320
theorem hpl4320OK (v:ℕ)(lo:4320≤v)(hi:v<4340):(ha v).ok=true ∧ hpl4320 v=hv v:=hlookup_auth 4320 20 _ hCert4320 v lo hi
abbrev hpl4340 :=hlookup 4340 hVal4340
theorem hpl4340OK (v:ℕ)(lo:4340≤v)(hi:v<4360):(ha v).ok=true ∧ hpl4340 v=hv v:=hlookup_auth 4340 20 _ hCert4340 v lo hi
abbrev hpl4360 :=hlookup 4360 hVal4360
theorem hpl4360OK (v:ℕ)(lo:4360≤v)(hi:v<4380):(ha v).ok=true ∧ hpl4360 v=hv v:=hlookup_auth 4360 20 _ hCert4360 v lo hi
abbrev hpl4380 :=hlookup 4380 hVal4380
theorem hpl4380OK (v:ℕ)(lo:4380≤v)(hi:v<4400):(ha v).ok=true ∧ hpl4380 v=hv v:=hlookup_auth 4380 20 _ hCert4380 v lo hi
def findHYG54 (v:ℕ):A344388.Fixed.Box:=(if v<4360 then (if v<4340 then hpl4320 v else hpl4340 v) else (if v<4380 then hpl4360 v else hpl4380 v))
theorem findHYG54OK (v:ℕ)(lo:4320≤v)(hi:v<4400):(ha v).ok=true ∧ findHYG54 v=hv v:=by
 unfold findHYG54
 split
 · split
   · exact hpl4320OK v (by omega) (by omega)
   · exact hpl4340OK v (by omega) (by omega)
 · split
   · exact hpl4360OK v (by omega) (by omega)
   · exact hpl4380OK v (by omega) (by omega)
#print axioms findHYG54OK
end A344388.FineRun
