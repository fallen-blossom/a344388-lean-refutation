import FXHDig
import HYT0
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
abbrev hpl0 :=hlookup 0 hVal0
theorem hpl0OK (v:ℕ)(lo:0≤v)(hi:v<20):(ha v).ok=true ∧ hpl0 v=hv v:=hlookup_auth 0 20 _ hCert0 v lo hi
abbrev hpl20 :=hlookup 20 hVal20
theorem hpl20OK (v:ℕ)(lo:20≤v)(hi:v<40):(ha v).ok=true ∧ hpl20 v=hv v:=hlookup_auth 20 20 _ hCert20 v lo hi
abbrev hpl40 :=hlookup 40 hVal40
theorem hpl40OK (v:ℕ)(lo:40≤v)(hi:v<60):(ha v).ok=true ∧ hpl40 v=hv v:=hlookup_auth 40 20 _ hCert40 v lo hi
abbrev hpl60 :=hlookup 60 hVal60
theorem hpl60OK (v:ℕ)(lo:60≤v)(hi:v<80):(ha v).ok=true ∧ hpl60 v=hv v:=hlookup_auth 60 20 _ hCert60 v lo hi
def findHYG0 (v:ℕ):A344388.Fixed.Box:=(if v<40 then (if v<20 then hpl0 v else hpl20 v) else (if v<60 then hpl40 v else hpl60 v))
theorem findHYG0OK (v:ℕ)(lo:0≤v)(hi:v<80):(ha v).ok=true ∧ findHYG0 v=hv v:=by
 unfold findHYG0
 split
 · split
   · exact hpl0OK v (by omega) (by omega)
   · exact hpl20OK v (by omega) (by omega)
 · split
   · exact hpl40OK v (by omega) (by omega)
   · exact hpl60OK v (by omega) (by omega)
#print axioms findHYG0OK
end A344388.FineRun
