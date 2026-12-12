import FXHDig
import HYT3
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl240 :=hlookup 240 hVal240
theorem hpl240OK (v:ℕ)(lo:240≤v)(hi:v<260):(ha v).ok=true ∧ hpl240 v=hv v:=hlookup_auth 240 20 _ hCert240 v lo hi
abbrev hpl260 :=hlookup 260 hVal260
theorem hpl260OK (v:ℕ)(lo:260≤v)(hi:v<280):(ha v).ok=true ∧ hpl260 v=hv v:=hlookup_auth 260 20 _ hCert260 v lo hi
abbrev hpl280 :=hlookup 280 hVal280
theorem hpl280OK (v:ℕ)(lo:280≤v)(hi:v<300):(ha v).ok=true ∧ hpl280 v=hv v:=hlookup_auth 280 20 _ hCert280 v lo hi
abbrev hpl300 :=hlookup 300 hVal300
theorem hpl300OK (v:ℕ)(lo:300≤v)(hi:v<320):(ha v).ok=true ∧ hpl300 v=hv v:=hlookup_auth 300 20 _ hCert300 v lo hi
def findHYG3 (v:ℕ):A344388.Fixed.Box:=(if v<280 then (if v<260 then hpl240 v else hpl260 v) else (if v<300 then hpl280 v else hpl300 v))
theorem findHYG3OK (v:ℕ)(lo:240≤v)(hi:v<320):(ha v).ok=true ∧ findHYG3 v=hv v:=by
 unfold findHYG3
 split
 · split
   · exact hpl240OK v (by omega) (by omega)
   · exact hpl260OK v (by omega) (by omega)
 · split
   · exact hpl280OK v (by omega) (by omega)
   · exact hpl300OK v (by omega) (by omega)
#print axioms findHYG3OK
end A344388.FineRun
