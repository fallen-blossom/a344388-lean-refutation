import FXHDig
import HYT53
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl4240 :=hlookup 4240 hVal4240
theorem hpl4240OK (v:ℕ)(lo:4240≤v)(hi:v<4260):(ha v).ok=true ∧ hpl4240 v=hv v:=hlookup_auth 4240 20 _ hCert4240 v lo hi
abbrev hpl4260 :=hlookup 4260 hVal4260
theorem hpl4260OK (v:ℕ)(lo:4260≤v)(hi:v<4280):(ha v).ok=true ∧ hpl4260 v=hv v:=hlookup_auth 4260 20 _ hCert4260 v lo hi
abbrev hpl4280 :=hlookup 4280 hVal4280
theorem hpl4280OK (v:ℕ)(lo:4280≤v)(hi:v<4300):(ha v).ok=true ∧ hpl4280 v=hv v:=hlookup_auth 4280 20 _ hCert4280 v lo hi
abbrev hpl4300 :=hlookup 4300 hVal4300
theorem hpl4300OK (v:ℕ)(lo:4300≤v)(hi:v<4320):(ha v).ok=true ∧ hpl4300 v=hv v:=hlookup_auth 4300 20 _ hCert4300 v lo hi
def findHYG53 (v:ℕ):A344388.Fixed.Box:=(if v<4280 then (if v<4260 then hpl4240 v else hpl4260 v) else (if v<4300 then hpl4280 v else hpl4300 v))
theorem findHYG53OK (v:ℕ)(lo:4240≤v)(hi:v<4320):(ha v).ok=true ∧ findHYG53 v=hv v:=by
 unfold findHYG53
 split
 · split
   · exact hpl4240OK v (by omega) (by omega)
   · exact hpl4260OK v (by omega) (by omega)
 · split
   · exact hpl4280OK v (by omega) (by omega)
   · exact hpl4300OK v (by omega) (by omega)
#print axioms findHYG53OK
end A344388.FineRun
