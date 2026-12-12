import FXHDig
import HYT61
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl4880 :=hlookup 4880 hVal4880
theorem hpl4880OK (v:ℕ)(lo:4880≤v)(hi:v<4900):(ha v).ok=true ∧ hpl4880 v=hv v:=hlookup_auth 4880 20 _ hCert4880 v lo hi
abbrev hpl4900 :=hlookup 4900 hVal4900
theorem hpl4900OK (v:ℕ)(lo:4900≤v)(hi:v<4920):(ha v).ok=true ∧ hpl4900 v=hv v:=hlookup_auth 4900 20 _ hCert4900 v lo hi
abbrev hpl4920 :=hlookup 4920 hVal4920
theorem hpl4920OK (v:ℕ)(lo:4920≤v)(hi:v<4940):(ha v).ok=true ∧ hpl4920 v=hv v:=hlookup_auth 4920 20 _ hCert4920 v lo hi
abbrev hpl4940 :=hlookup 4940 hVal4940
theorem hpl4940OK (v:ℕ)(lo:4940≤v)(hi:v<4960):(ha v).ok=true ∧ hpl4940 v=hv v:=hlookup_auth 4940 20 _ hCert4940 v lo hi
def findHYG61 (v:ℕ):A344388.Fixed.Box:=(if v<4920 then (if v<4900 then hpl4880 v else hpl4900 v) else (if v<4940 then hpl4920 v else hpl4940 v))
theorem findHYG61OK (v:ℕ)(lo:4880≤v)(hi:v<4960):(ha v).ok=true ∧ findHYG61 v=hv v:=by
 unfold findHYG61
 split
 · split
   · exact hpl4880OK v (by omega) (by omega)
   · exact hpl4900OK v (by omega) (by omega)
 · split
   · exact hpl4920OK v (by omega) (by omega)
   · exact hpl4940OK v (by omega) (by omega)
#print axioms findHYG61OK
end A344388.FineRun
