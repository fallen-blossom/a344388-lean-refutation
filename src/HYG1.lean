import FXHDig
import HYT1
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl80 :=hlookup 80 hVal80
theorem hpl80OK (v:ℕ)(lo:80≤v)(hi:v<100):(ha v).ok=true ∧ hpl80 v=hv v:=hlookup_auth 80 20 _ hCert80 v lo hi
abbrev hpl100 :=hlookup 100 hVal100
theorem hpl100OK (v:ℕ)(lo:100≤v)(hi:v<120):(ha v).ok=true ∧ hpl100 v=hv v:=hlookup_auth 100 20 _ hCert100 v lo hi
abbrev hpl120 :=hlookup 120 hVal120
theorem hpl120OK (v:ℕ)(lo:120≤v)(hi:v<140):(ha v).ok=true ∧ hpl120 v=hv v:=hlookup_auth 120 20 _ hCert120 v lo hi
abbrev hpl140 :=hlookup 140 hVal140
theorem hpl140OK (v:ℕ)(lo:140≤v)(hi:v<160):(ha v).ok=true ∧ hpl140 v=hv v:=hlookup_auth 140 20 _ hCert140 v lo hi
def findHYG1 (v:ℕ):A344388.Fixed.Box:=(if v<120 then (if v<100 then hpl80 v else hpl100 v) else (if v<140 then hpl120 v else hpl140 v))
theorem findHYG1OK (v:ℕ)(lo:80≤v)(hi:v<160):(ha v).ok=true ∧ findHYG1 v=hv v:=by
 unfold findHYG1
 split
 · split
   · exact hpl80OK v (by omega) (by omega)
   · exact hpl100OK v (by omega) (by omega)
 · split
   · exact hpl120OK v (by omega) (by omega)
   · exact hpl140OK v (by omega) (by omega)
#print axioms findHYG1OK
end A344388.FineRun
