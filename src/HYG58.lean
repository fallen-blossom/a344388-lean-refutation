import FXHDig
import HYT58
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl4640 :=hlookup 4640 hVal4640
theorem hpl4640OK (v:ℕ)(lo:4640≤v)(hi:v<4660):(ha v).ok=true ∧ hpl4640 v=hv v:=hlookup_auth 4640 20 _ hCert4640 v lo hi
abbrev hpl4660 :=hlookup 4660 hVal4660
theorem hpl4660OK (v:ℕ)(lo:4660≤v)(hi:v<4680):(ha v).ok=true ∧ hpl4660 v=hv v:=hlookup_auth 4660 20 _ hCert4660 v lo hi
abbrev hpl4680 :=hlookup 4680 hVal4680
theorem hpl4680OK (v:ℕ)(lo:4680≤v)(hi:v<4700):(ha v).ok=true ∧ hpl4680 v=hv v:=hlookup_auth 4680 20 _ hCert4680 v lo hi
abbrev hpl4700 :=hlookup 4700 hVal4700
theorem hpl4700OK (v:ℕ)(lo:4700≤v)(hi:v<4720):(ha v).ok=true ∧ hpl4700 v=hv v:=hlookup_auth 4700 20 _ hCert4700 v lo hi
def findHYG58 (v:ℕ):A344388.Fixed.Box:=(if v<4680 then (if v<4660 then hpl4640 v else hpl4660 v) else (if v<4700 then hpl4680 v else hpl4700 v))
theorem findHYG58OK (v:ℕ)(lo:4640≤v)(hi:v<4720):(ha v).ok=true ∧ findHYG58 v=hv v:=by
 unfold findHYG58
 split
 · split
   · exact hpl4640OK v (by omega) (by omega)
   · exact hpl4660OK v (by omega) (by omega)
 · split
   · exact hpl4680OK v (by omega) (by omega)
   · exact hpl4700OK v (by omega) (by omega)
#print axioms findHYG58OK
end A344388.FineRun
