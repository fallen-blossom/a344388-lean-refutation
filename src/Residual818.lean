import Bound0
import Bound1
import Bound2
import Bound3
import Bound4
import Bound5
import Bound6
import Bound7
import Bound8
import Bound9
import Bound10
import Bound11
import Bound12
import Bound13
import Bound14
import Bound15
import Bound16
import Bound17
import Bound18
import Bound19
import Bound20
import Bound21
import Bound22
import Bound23
import Bound24
import Bound25
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.EndToEnd
open PackedTaylor Fixed
theorem residual818 (p:ℕ)(hp:p<818):Residual p:=by
 rw [show p=32*(p/32)+p%32 by omega]
 have rem:p%32<32:=Nat.mod_lt _ (by decide)
 have b:p/32<26:=by omega
 by_cases e0:p/32=0
 · rw [e0];exact tile0 _ rem
 by_cases e1:p/32=1
 · rw [e1];exact tile1 _ rem
 by_cases e2:p/32=2
 · rw [e2];exact tile2 _ rem
 by_cases e3:p/32=3
 · rw [e3];exact tile3 _ rem
 by_cases e4:p/32=4
 · rw [e4];exact tile4 _ rem
 by_cases e5:p/32=5
 · rw [e5];exact tile5 _ rem
 by_cases e6:p/32=6
 · rw [e6];exact tile6 _ rem
 by_cases e7:p/32=7
 · rw [e7];exact tile7 _ rem
 by_cases e8:p/32=8
 · rw [e8];exact tile8 _ rem
 by_cases e9:p/32=9
 · rw [e9];exact tile9 _ rem
 by_cases e10:p/32=10
 · rw [e10];exact tile10 _ rem
 by_cases e11:p/32=11
 · rw [e11];exact tile11 _ rem
 by_cases e12:p/32=12
 · rw [e12];exact tile12 _ rem
 by_cases e13:p/32=13
 · rw [e13];exact tile13 _ rem
 by_cases e14:p/32=14
 · rw [e14];exact tile14 _ rem
 by_cases e15:p/32=15
 · rw [e15];exact tile15 _ rem
 by_cases e16:p/32=16
 · rw [e16];exact tile16 _ rem
 by_cases e17:p/32=17
 · rw [e17];exact tile17 _ rem
 by_cases e18:p/32=18
 · rw [e18];exact tile18 _ rem
 by_cases e19:p/32=19
 · rw [e19];exact tile19 _ rem
 by_cases e20:p/32=20
 · rw [e20];exact tile20 _ rem
 by_cases e21:p/32=21
 · rw [e21];exact tile21 _ rem
 by_cases e22:p/32=22
 · rw [e22];exact tile22 _ rem
 by_cases e23:p/32=23
 · rw [e23];exact tile23 _ rem
 by_cases e24:p/32=24
 · rw [e24];exact tile24 _ rem
 have e:p/32=25:=by omega
 rw [e];apply tile25;omega
#print axioms residual818
end A344388.EndToEnd
