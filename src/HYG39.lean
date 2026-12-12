import FXHDig
import HYT39
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl3120 :=hlookup 3120 hVal3120
theorem hpl3120OK (v:ℕ)(lo:3120≤v)(hi:v<3140):(ha v).ok=true ∧ hpl3120 v=hv v:=hlookup_auth 3120 20 _ hCert3120 v lo hi
abbrev hpl3140 :=hlookup 3140 hVal3140
theorem hpl3140OK (v:ℕ)(lo:3140≤v)(hi:v<3160):(ha v).ok=true ∧ hpl3140 v=hv v:=hlookup_auth 3140 20 _ hCert3140 v lo hi
abbrev hpl3160 :=hlookup 3160 hVal3160
theorem hpl3160OK (v:ℕ)(lo:3160≤v)(hi:v<3180):(ha v).ok=true ∧ hpl3160 v=hv v:=hlookup_auth 3160 20 _ hCert3160 v lo hi
abbrev hpl3180 :=hlookup 3180 hVal3180
theorem hpl3180OK (v:ℕ)(lo:3180≤v)(hi:v<3200):(ha v).ok=true ∧ hpl3180 v=hv v:=hlookup_auth 3180 20 _ hCert3180 v lo hi
def findHYG39 (v:ℕ):A344388.Fixed.Box:=(if v<3160 then (if v<3140 then hpl3120 v else hpl3140 v) else (if v<3180 then hpl3160 v else hpl3180 v))
theorem findHYG39OK (v:ℕ)(lo:3120≤v)(hi:v<3200):(ha v).ok=true ∧ findHYG39 v=hv v:=by
 unfold findHYG39
 split
 · split
   · exact hpl3120OK v (by omega) (by omega)
   · exact hpl3140OK v (by omega) (by omega)
 · split
   · exact hpl3160OK v (by omega) (by omega)
   · exact hpl3180OK v (by omega) (by omega)
#print axioms findHYG39OK
end A344388.FineRun
