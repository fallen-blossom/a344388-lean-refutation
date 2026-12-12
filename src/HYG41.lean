import FXHDig
import HYT41
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl3280 :=hlookup 3280 hVal3280
theorem hpl3280OK (v:ℕ)(lo:3280≤v)(hi:v<3300):(ha v).ok=true ∧ hpl3280 v=hv v:=hlookup_auth 3280 20 _ hCert3280 v lo hi
abbrev hpl3300 :=hlookup 3300 hVal3300
theorem hpl3300OK (v:ℕ)(lo:3300≤v)(hi:v<3320):(ha v).ok=true ∧ hpl3300 v=hv v:=hlookup_auth 3300 20 _ hCert3300 v lo hi
abbrev hpl3320 :=hlookup 3320 hVal3320
theorem hpl3320OK (v:ℕ)(lo:3320≤v)(hi:v<3340):(ha v).ok=true ∧ hpl3320 v=hv v:=hlookup_auth 3320 20 _ hCert3320 v lo hi
abbrev hpl3340 :=hlookup 3340 hVal3340
theorem hpl3340OK (v:ℕ)(lo:3340≤v)(hi:v<3360):(ha v).ok=true ∧ hpl3340 v=hv v:=hlookup_auth 3340 20 _ hCert3340 v lo hi
def findHYG41 (v:ℕ):A344388.Fixed.Box:=(if v<3320 then (if v<3300 then hpl3280 v else hpl3300 v) else (if v<3340 then hpl3320 v else hpl3340 v))
theorem findHYG41OK (v:ℕ)(lo:3280≤v)(hi:v<3360):(ha v).ok=true ∧ findHYG41 v=hv v:=by
 unfold findHYG41
 split
 · split
   · exact hpl3280OK v (by omega) (by omega)
   · exact hpl3300OK v (by omega) (by omega)
 · split
   · exact hpl3320OK v (by omega) (by omega)
   · exact hpl3340OK v (by omega) (by omega)
#print axioms findHYG41OK
end A344388.FineRun
