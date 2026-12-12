import FXHDig
import HYT4
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl320 :=hlookup 320 hVal320
theorem hpl320OK (v:ℕ)(lo:320≤v)(hi:v<340):(ha v).ok=true ∧ hpl320 v=hv v:=hlookup_auth 320 20 _ hCert320 v lo hi
abbrev hpl340 :=hlookup 340 hVal340
theorem hpl340OK (v:ℕ)(lo:340≤v)(hi:v<360):(ha v).ok=true ∧ hpl340 v=hv v:=hlookup_auth 340 20 _ hCert340 v lo hi
abbrev hpl360 :=hlookup 360 hVal360
theorem hpl360OK (v:ℕ)(lo:360≤v)(hi:v<380):(ha v).ok=true ∧ hpl360 v=hv v:=hlookup_auth 360 20 _ hCert360 v lo hi
abbrev hpl380 :=hlookup 380 hVal380
theorem hpl380OK (v:ℕ)(lo:380≤v)(hi:v<400):(ha v).ok=true ∧ hpl380 v=hv v:=hlookup_auth 380 20 _ hCert380 v lo hi
def findHYG4 (v:ℕ):A344388.Fixed.Box:=(if v<360 then (if v<340 then hpl320 v else hpl340 v) else (if v<380 then hpl360 v else hpl380 v))
theorem findHYG4OK (v:ℕ)(lo:320≤v)(hi:v<400):(ha v).ok=true ∧ findHYG4 v=hv v:=by
 unfold findHYG4
 split
 · split
   · exact hpl320OK v (by omega) (by omega)
   · exact hpl340OK v (by omega) (by omega)
 · split
   · exact hpl360OK v (by omega) (by omega)
   · exact hpl380OK v (by omega) (by omega)
#print axioms findHYG4OK
end A344388.FineRun
