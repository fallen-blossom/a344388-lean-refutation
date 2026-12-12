import FXHDig
import HYT40
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl3200 :=hlookup 3200 hVal3200
theorem hpl3200OK (v:ℕ)(lo:3200≤v)(hi:v<3220):(ha v).ok=true ∧ hpl3200 v=hv v:=hlookup_auth 3200 20 _ hCert3200 v lo hi
abbrev hpl3220 :=hlookup 3220 hVal3220
theorem hpl3220OK (v:ℕ)(lo:3220≤v)(hi:v<3240):(ha v).ok=true ∧ hpl3220 v=hv v:=hlookup_auth 3220 20 _ hCert3220 v lo hi
abbrev hpl3240 :=hlookup 3240 hVal3240
theorem hpl3240OK (v:ℕ)(lo:3240≤v)(hi:v<3260):(ha v).ok=true ∧ hpl3240 v=hv v:=hlookup_auth 3240 20 _ hCert3240 v lo hi
abbrev hpl3260 :=hlookup 3260 hVal3260
theorem hpl3260OK (v:ℕ)(lo:3260≤v)(hi:v<3280):(ha v).ok=true ∧ hpl3260 v=hv v:=hlookup_auth 3260 20 _ hCert3260 v lo hi
def findHYG40 (v:ℕ):A344388.Fixed.Box:=(if v<3240 then (if v<3220 then hpl3200 v else hpl3220 v) else (if v<3260 then hpl3240 v else hpl3260 v))
theorem findHYG40OK (v:ℕ)(lo:3200≤v)(hi:v<3280):(ha v).ok=true ∧ findHYG40 v=hv v:=by
 unfold findHYG40
 split
 · split
   · exact hpl3200OK v (by omega) (by omega)
   · exact hpl3220OK v (by omega) (by omega)
 · split
   · exact hpl3240OK v (by omega) (by omega)
   · exact hpl3260OK v (by omega) (by omega)
#print axioms findHYG40OK
end A344388.FineRun
