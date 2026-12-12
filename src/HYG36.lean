import FXHDig
import HYT36
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl2880 :=hlookup 2880 hVal2880
theorem hpl2880OK (v:ℕ)(lo:2880≤v)(hi:v<2900):(ha v).ok=true ∧ hpl2880 v=hv v:=hlookup_auth 2880 20 _ hCert2880 v lo hi
abbrev hpl2900 :=hlookup 2900 hVal2900
theorem hpl2900OK (v:ℕ)(lo:2900≤v)(hi:v<2920):(ha v).ok=true ∧ hpl2900 v=hv v:=hlookup_auth 2900 20 _ hCert2900 v lo hi
abbrev hpl2920 :=hlookup 2920 hVal2920
theorem hpl2920OK (v:ℕ)(lo:2920≤v)(hi:v<2940):(ha v).ok=true ∧ hpl2920 v=hv v:=hlookup_auth 2920 20 _ hCert2920 v lo hi
abbrev hpl2940 :=hlookup 2940 hVal2940
theorem hpl2940OK (v:ℕ)(lo:2940≤v)(hi:v<2960):(ha v).ok=true ∧ hpl2940 v=hv v:=hlookup_auth 2940 20 _ hCert2940 v lo hi
def findHYG36 (v:ℕ):A344388.Fixed.Box:=(if v<2920 then (if v<2900 then hpl2880 v else hpl2900 v) else (if v<2940 then hpl2920 v else hpl2940 v))
theorem findHYG36OK (v:ℕ)(lo:2880≤v)(hi:v<2960):(ha v).ok=true ∧ findHYG36 v=hv v:=by
 unfold findHYG36
 split
 · split
   · exact hpl2880OK v (by omega) (by omega)
   · exact hpl2900OK v (by omega) (by omega)
 · split
   · exact hpl2920OK v (by omega) (by omega)
   · exact hpl2940OK v (by omega) (by omega)
#print axioms findHYG36OK
end A344388.FineRun
