import FXHDig
import HYT73
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl5840 :=hlookup 5840 hVal5840
theorem hpl5840OK (v:ℕ)(lo:5840≤v)(hi:v<5860):(ha v).ok=true ∧ hpl5840 v=hv v:=hlookup_auth 5840 20 _ hCert5840 v lo hi
abbrev hpl5860 :=hlookup 5860 hVal5860
theorem hpl5860OK (v:ℕ)(lo:5860≤v)(hi:v<5880):(ha v).ok=true ∧ hpl5860 v=hv v:=hlookup_auth 5860 20 _ hCert5860 v lo hi
abbrev hpl5880 :=hlookup 5880 hVal5880
theorem hpl5880OK (v:ℕ)(lo:5880≤v)(hi:v<5900):(ha v).ok=true ∧ hpl5880 v=hv v:=hlookup_auth 5880 20 _ hCert5880 v lo hi
abbrev hpl5900 :=hlookup 5900 hVal5900
theorem hpl5900OK (v:ℕ)(lo:5900≤v)(hi:v<5920):(ha v).ok=true ∧ hpl5900 v=hv v:=hlookup_auth 5900 20 _ hCert5900 v lo hi
def findHYG73 (v:ℕ):A344388.Fixed.Box:=(if v<5880 then (if v<5860 then hpl5840 v else hpl5860 v) else (if v<5900 then hpl5880 v else hpl5900 v))
theorem findHYG73OK (v:ℕ)(lo:5840≤v)(hi:v<5920):(ha v).ok=true ∧ findHYG73 v=hv v:=by
 unfold findHYG73
 split
 · split
   · exact hpl5840OK v (by omega) (by omega)
   · exact hpl5860OK v (by omega) (by omega)
 · split
   · exact hpl5880OK v (by omega) (by omega)
   · exact hpl5900OK v (by omega) (by omega)
#print axioms findHYG73OK
end A344388.FineRun
