import FXHDig
import HYT8
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl640 :=hlookup 640 hVal640
theorem hpl640OK (v:ℕ)(lo:640≤v)(hi:v<660):(ha v).ok=true ∧ hpl640 v=hv v:=hlookup_auth 640 20 _ hCert640 v lo hi
abbrev hpl660 :=hlookup 660 hVal660
theorem hpl660OK (v:ℕ)(lo:660≤v)(hi:v<680):(ha v).ok=true ∧ hpl660 v=hv v:=hlookup_auth 660 20 _ hCert660 v lo hi
abbrev hpl680 :=hlookup 680 hVal680
theorem hpl680OK (v:ℕ)(lo:680≤v)(hi:v<700):(ha v).ok=true ∧ hpl680 v=hv v:=hlookup_auth 680 20 _ hCert680 v lo hi
abbrev hpl700 :=hlookup 700 hVal700
theorem hpl700OK (v:ℕ)(lo:700≤v)(hi:v<720):(ha v).ok=true ∧ hpl700 v=hv v:=hlookup_auth 700 20 _ hCert700 v lo hi
def findHYG8 (v:ℕ):A344388.Fixed.Box:=(if v<680 then (if v<660 then hpl640 v else hpl660 v) else (if v<700 then hpl680 v else hpl700 v))
theorem findHYG8OK (v:ℕ)(lo:640≤v)(hi:v<720):(ha v).ok=true ∧ findHYG8 v=hv v:=by
 unfold findHYG8
 split
 · split
   · exact hpl640OK v (by omega) (by omega)
   · exact hpl660OK v (by omega) (by omega)
 · split
   · exact hpl680OK v (by omega) (by omega)
   · exact hpl700OK v (by omega) (by omega)
#print axioms findHYG8OK
end A344388.FineRun
