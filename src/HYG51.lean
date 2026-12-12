import FXHDig
import HYT51
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl4080 :=hlookup 4080 hVal4080
theorem hpl4080OK (v:ℕ)(lo:4080≤v)(hi:v<4100):(ha v).ok=true ∧ hpl4080 v=hv v:=hlookup_auth 4080 20 _ hCert4080 v lo hi
abbrev hpl4100 :=hlookup 4100 hVal4100
theorem hpl4100OK (v:ℕ)(lo:4100≤v)(hi:v<4120):(ha v).ok=true ∧ hpl4100 v=hv v:=hlookup_auth 4100 20 _ hCert4100 v lo hi
abbrev hpl4120 :=hlookup 4120 hVal4120
theorem hpl4120OK (v:ℕ)(lo:4120≤v)(hi:v<4140):(ha v).ok=true ∧ hpl4120 v=hv v:=hlookup_auth 4120 20 _ hCert4120 v lo hi
abbrev hpl4140 :=hlookup 4140 hVal4140
theorem hpl4140OK (v:ℕ)(lo:4140≤v)(hi:v<4160):(ha v).ok=true ∧ hpl4140 v=hv v:=hlookup_auth 4140 20 _ hCert4140 v lo hi
def findHYG51 (v:ℕ):A344388.Fixed.Box:=(if v<4120 then (if v<4100 then hpl4080 v else hpl4100 v) else (if v<4140 then hpl4120 v else hpl4140 v))
theorem findHYG51OK (v:ℕ)(lo:4080≤v)(hi:v<4160):(ha v).ok=true ∧ findHYG51 v=hv v:=by
 unfold findHYG51
 split
 · split
   · exact hpl4080OK v (by omega) (by omega)
   · exact hpl4100OK v (by omega) (by omega)
 · split
   · exact hpl4120OK v (by omega) (by omega)
   · exact hpl4140OK v (by omega) (by omega)
#print axioms findHYG51OK
end A344388.FineRun
