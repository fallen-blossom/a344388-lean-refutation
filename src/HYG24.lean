import FXHDig
import HYT24
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl1920 :=hlookup 1920 hVal1920
theorem hpl1920OK (v:ℕ)(lo:1920≤v)(hi:v<1940):(ha v).ok=true ∧ hpl1920 v=hv v:=hlookup_auth 1920 20 _ hCert1920 v lo hi
abbrev hpl1940 :=hlookup 1940 hVal1940
theorem hpl1940OK (v:ℕ)(lo:1940≤v)(hi:v<1960):(ha v).ok=true ∧ hpl1940 v=hv v:=hlookup_auth 1940 20 _ hCert1940 v lo hi
abbrev hpl1960 :=hlookup 1960 hVal1960
theorem hpl1960OK (v:ℕ)(lo:1960≤v)(hi:v<1980):(ha v).ok=true ∧ hpl1960 v=hv v:=hlookup_auth 1960 20 _ hCert1960 v lo hi
abbrev hpl1980 :=hlookup 1980 hVal1980
theorem hpl1980OK (v:ℕ)(lo:1980≤v)(hi:v<2000):(ha v).ok=true ∧ hpl1980 v=hv v:=hlookup_auth 1980 20 _ hCert1980 v lo hi
def findHYG24 (v:ℕ):A344388.Fixed.Box:=(if v<1960 then (if v<1940 then hpl1920 v else hpl1940 v) else (if v<1980 then hpl1960 v else hpl1980 v))
theorem findHYG24OK (v:ℕ)(lo:1920≤v)(hi:v<2000):(ha v).ok=true ∧ findHYG24 v=hv v:=by
 unfold findHYG24
 split
 · split
   · exact hpl1920OK v (by omega) (by omega)
   · exact hpl1940OK v (by omega) (by omega)
 · split
   · exact hpl1960OK v (by omega) (by omega)
   · exact hpl1980OK v (by omega) (by omega)
#print axioms findHYG24OK
end A344388.FineRun
