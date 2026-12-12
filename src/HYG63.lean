import FXHDig
import HYT63
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl5040 :=hlookup 5040 hVal5040
theorem hpl5040OK (v:ℕ)(lo:5040≤v)(hi:v<5060):(ha v).ok=true ∧ hpl5040 v=hv v:=hlookup_auth 5040 20 _ hCert5040 v lo hi
abbrev hpl5060 :=hlookup 5060 hVal5060
theorem hpl5060OK (v:ℕ)(lo:5060≤v)(hi:v<5080):(ha v).ok=true ∧ hpl5060 v=hv v:=hlookup_auth 5060 20 _ hCert5060 v lo hi
abbrev hpl5080 :=hlookup 5080 hVal5080
theorem hpl5080OK (v:ℕ)(lo:5080≤v)(hi:v<5100):(ha v).ok=true ∧ hpl5080 v=hv v:=hlookup_auth 5080 20 _ hCert5080 v lo hi
abbrev hpl5100 :=hlookup 5100 hVal5100
theorem hpl5100OK (v:ℕ)(lo:5100≤v)(hi:v<5120):(ha v).ok=true ∧ hpl5100 v=hv v:=hlookup_auth 5100 20 _ hCert5100 v lo hi
def findHYG63 (v:ℕ):A344388.Fixed.Box:=(if v<5080 then (if v<5060 then hpl5040 v else hpl5060 v) else (if v<5100 then hpl5080 v else hpl5100 v))
theorem findHYG63OK (v:ℕ)(lo:5040≤v)(hi:v<5120):(ha v).ok=true ∧ findHYG63 v=hv v:=by
 unfold findHYG63
 split
 · split
   · exact hpl5040OK v (by omega) (by omega)
   · exact hpl5060OK v (by omega) (by omega)
 · split
   · exact hpl5080OK v (by omega) (by omega)
   · exact hpl5100OK v (by omega) (by omega)
#print axioms findHYG63OK
end A344388.FineRun
