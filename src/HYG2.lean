import FXHDig
import HYT2
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl160 :=hlookup 160 hVal160
theorem hpl160OK (v:ℕ)(lo:160≤v)(hi:v<180):(ha v).ok=true ∧ hpl160 v=hv v:=hlookup_auth 160 20 _ hCert160 v lo hi
abbrev hpl180 :=hlookup 180 hVal180
theorem hpl180OK (v:ℕ)(lo:180≤v)(hi:v<200):(ha v).ok=true ∧ hpl180 v=hv v:=hlookup_auth 180 20 _ hCert180 v lo hi
abbrev hpl200 :=hlookup 200 hVal200
theorem hpl200OK (v:ℕ)(lo:200≤v)(hi:v<220):(ha v).ok=true ∧ hpl200 v=hv v:=hlookup_auth 200 20 _ hCert200 v lo hi
abbrev hpl220 :=hlookup 220 hVal220
theorem hpl220OK (v:ℕ)(lo:220≤v)(hi:v<240):(ha v).ok=true ∧ hpl220 v=hv v:=hlookup_auth 220 20 _ hCert220 v lo hi
def findHYG2 (v:ℕ):A344388.Fixed.Box:=(if v<200 then (if v<180 then hpl160 v else hpl180 v) else (if v<220 then hpl200 v else hpl220 v))
theorem findHYG2OK (v:ℕ)(lo:160≤v)(hi:v<240):(ha v).ok=true ∧ findHYG2 v=hv v:=by
 unfold findHYG2
 split
 · split
   · exact hpl160OK v (by omega) (by omega)
   · exact hpl180OK v (by omega) (by omega)
 · split
   · exact hpl200OK v (by omega) (by omega)
   · exact hpl220OK v (by omega) (by omega)
#print axioms findHYG2OK
end A344388.FineRun
