import FXHDig
import HYT52
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl4160 :=hlookup 4160 hVal4160
theorem hpl4160OK (v:ℕ)(lo:4160≤v)(hi:v<4180):(ha v).ok=true ∧ hpl4160 v=hv v:=hlookup_auth 4160 20 _ hCert4160 v lo hi
abbrev hpl4180 :=hlookup 4180 hVal4180
theorem hpl4180OK (v:ℕ)(lo:4180≤v)(hi:v<4200):(ha v).ok=true ∧ hpl4180 v=hv v:=hlookup_auth 4180 20 _ hCert4180 v lo hi
abbrev hpl4200 :=hlookup 4200 hVal4200
theorem hpl4200OK (v:ℕ)(lo:4200≤v)(hi:v<4220):(ha v).ok=true ∧ hpl4200 v=hv v:=hlookup_auth 4200 20 _ hCert4200 v lo hi
abbrev hpl4220 :=hlookup 4220 hVal4220
theorem hpl4220OK (v:ℕ)(lo:4220≤v)(hi:v<4240):(ha v).ok=true ∧ hpl4220 v=hv v:=hlookup_auth 4220 20 _ hCert4220 v lo hi
def findHYG52 (v:ℕ):A344388.Fixed.Box:=(if v<4200 then (if v<4180 then hpl4160 v else hpl4180 v) else (if v<4220 then hpl4200 v else hpl4220 v))
theorem findHYG52OK (v:ℕ)(lo:4160≤v)(hi:v<4240):(ha v).ok=true ∧ findHYG52 v=hv v:=by
 unfold findHYG52
 split
 · split
   · exact hpl4160OK v (by omega) (by omega)
   · exact hpl4180OK v (by omega) (by omega)
 · split
   · exact hpl4200OK v (by omega) (by omega)
   · exact hpl4220OK v (by omega) (by omega)
#print axioms findHYG52OK
end A344388.FineRun
