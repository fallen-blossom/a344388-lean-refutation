import FXHDig
import HYT35
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl2800 :=hlookup 2800 hVal2800
theorem hpl2800OK (v:ℕ)(lo:2800≤v)(hi:v<2820):(ha v).ok=true ∧ hpl2800 v=hv v:=hlookup_auth 2800 20 _ hCert2800 v lo hi
abbrev hpl2820 :=hlookup 2820 hVal2820
theorem hpl2820OK (v:ℕ)(lo:2820≤v)(hi:v<2840):(ha v).ok=true ∧ hpl2820 v=hv v:=hlookup_auth 2820 20 _ hCert2820 v lo hi
abbrev hpl2840 :=hlookup 2840 hVal2840
theorem hpl2840OK (v:ℕ)(lo:2840≤v)(hi:v<2860):(ha v).ok=true ∧ hpl2840 v=hv v:=hlookup_auth 2840 20 _ hCert2840 v lo hi
abbrev hpl2860 :=hlookup 2860 hVal2860
theorem hpl2860OK (v:ℕ)(lo:2860≤v)(hi:v<2880):(ha v).ok=true ∧ hpl2860 v=hv v:=hlookup_auth 2860 20 _ hCert2860 v lo hi
def findHYG35 (v:ℕ):A344388.Fixed.Box:=(if v<2840 then (if v<2820 then hpl2800 v else hpl2820 v) else (if v<2860 then hpl2840 v else hpl2860 v))
theorem findHYG35OK (v:ℕ)(lo:2800≤v)(hi:v<2880):(ha v).ok=true ∧ findHYG35 v=hv v:=by
 unfold findHYG35
 split
 · split
   · exact hpl2800OK v (by omega) (by omega)
   · exact hpl2820OK v (by omega) (by omega)
 · split
   · exact hpl2840OK v (by omega) (by omega)
   · exact hpl2860OK v (by omega) (by omega)
#print axioms findHYG35OK
end A344388.FineRun
