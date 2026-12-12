import FXHDig
import HYT64
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl5120 :=hlookup 5120 hVal5120
theorem hpl5120OK (v:ℕ)(lo:5120≤v)(hi:v<5140):(ha v).ok=true ∧ hpl5120 v=hv v:=hlookup_auth 5120 20 _ hCert5120 v lo hi
abbrev hpl5140 :=hlookup 5140 hVal5140
theorem hpl5140OK (v:ℕ)(lo:5140≤v)(hi:v<5160):(ha v).ok=true ∧ hpl5140 v=hv v:=hlookup_auth 5140 20 _ hCert5140 v lo hi
abbrev hpl5160 :=hlookup 5160 hVal5160
theorem hpl5160OK (v:ℕ)(lo:5160≤v)(hi:v<5180):(ha v).ok=true ∧ hpl5160 v=hv v:=hlookup_auth 5160 20 _ hCert5160 v lo hi
abbrev hpl5180 :=hlookup 5180 hVal5180
theorem hpl5180OK (v:ℕ)(lo:5180≤v)(hi:v<5200):(ha v).ok=true ∧ hpl5180 v=hv v:=hlookup_auth 5180 20 _ hCert5180 v lo hi
def findHYG64 (v:ℕ):A344388.Fixed.Box:=(if v<5160 then (if v<5140 then hpl5120 v else hpl5140 v) else (if v<5180 then hpl5160 v else hpl5180 v))
theorem findHYG64OK (v:ℕ)(lo:5120≤v)(hi:v<5200):(ha v).ok=true ∧ findHYG64 v=hv v:=by
 unfold findHYG64
 split
 · split
   · exact hpl5120OK v (by omega) (by omega)
   · exact hpl5140OK v (by omega) (by omega)
 · split
   · exact hpl5160OK v (by omega) (by omega)
   · exact hpl5180OK v (by omega) (by omega)
#print axioms findHYG64OK
end A344388.FineRun
