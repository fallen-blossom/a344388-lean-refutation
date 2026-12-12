import FXHDig
import HYT45
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl3600 :=hlookup 3600 hVal3600
theorem hpl3600OK (v:ℕ)(lo:3600≤v)(hi:v<3620):(ha v).ok=true ∧ hpl3600 v=hv v:=hlookup_auth 3600 20 _ hCert3600 v lo hi
abbrev hpl3620 :=hlookup 3620 hVal3620
theorem hpl3620OK (v:ℕ)(lo:3620≤v)(hi:v<3640):(ha v).ok=true ∧ hpl3620 v=hv v:=hlookup_auth 3620 20 _ hCert3620 v lo hi
abbrev hpl3640 :=hlookup 3640 hVal3640
theorem hpl3640OK (v:ℕ)(lo:3640≤v)(hi:v<3660):(ha v).ok=true ∧ hpl3640 v=hv v:=hlookup_auth 3640 20 _ hCert3640 v lo hi
abbrev hpl3660 :=hlookup 3660 hVal3660
theorem hpl3660OK (v:ℕ)(lo:3660≤v)(hi:v<3680):(ha v).ok=true ∧ hpl3660 v=hv v:=hlookup_auth 3660 20 _ hCert3660 v lo hi
def findHYG45 (v:ℕ):A344388.Fixed.Box:=(if v<3640 then (if v<3620 then hpl3600 v else hpl3620 v) else (if v<3660 then hpl3640 v else hpl3660 v))
theorem findHYG45OK (v:ℕ)(lo:3600≤v)(hi:v<3680):(ha v).ok=true ∧ findHYG45 v=hv v:=by
 unfold findHYG45
 split
 · split
   · exact hpl3600OK v (by omega) (by omega)
   · exact hpl3620OK v (by omega) (by omega)
 · split
   · exact hpl3640OK v (by omega) (by omega)
   · exact hpl3660OK v (by omega) (by omega)
#print axioms findHYG45OK
end A344388.FineRun
