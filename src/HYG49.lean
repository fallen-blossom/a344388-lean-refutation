import FXHDig
import HYT49
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl3920 :=hlookup 3920 hVal3920
theorem hpl3920OK (v:ℕ)(lo:3920≤v)(hi:v<3940):(ha v).ok=true ∧ hpl3920 v=hv v:=hlookup_auth 3920 20 _ hCert3920 v lo hi
abbrev hpl3940 :=hlookup 3940 hVal3940
theorem hpl3940OK (v:ℕ)(lo:3940≤v)(hi:v<3960):(ha v).ok=true ∧ hpl3940 v=hv v:=hlookup_auth 3940 20 _ hCert3940 v lo hi
abbrev hpl3960 :=hlookup 3960 hVal3960
theorem hpl3960OK (v:ℕ)(lo:3960≤v)(hi:v<3980):(ha v).ok=true ∧ hpl3960 v=hv v:=hlookup_auth 3960 20 _ hCert3960 v lo hi
abbrev hpl3980 :=hlookup 3980 hVal3980
theorem hpl3980OK (v:ℕ)(lo:3980≤v)(hi:v<4000):(ha v).ok=true ∧ hpl3980 v=hv v:=hlookup_auth 3980 20 _ hCert3980 v lo hi
def findHYG49 (v:ℕ):A344388.Fixed.Box:=(if v<3960 then (if v<3940 then hpl3920 v else hpl3940 v) else (if v<3980 then hpl3960 v else hpl3980 v))
theorem findHYG49OK (v:ℕ)(lo:3920≤v)(hi:v<4000):(ha v).ok=true ∧ findHYG49 v=hv v:=by
 unfold findHYG49
 split
 · split
   · exact hpl3920OK v (by omega) (by omega)
   · exact hpl3940OK v (by omega) (by omega)
 · split
   · exact hpl3960OK v (by omega) (by omega)
   · exact hpl3980OK v (by omega) (by omega)
#print axioms findHYG49OK
end A344388.FineRun
