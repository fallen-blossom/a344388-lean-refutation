import FGHEnd8
import FGConv156
import FGConv157
import FGConv158
import FGConv159
import FGConv160
import FGConv161
import FGConv162
import FGConv163
import FGConv164
import FGConv165
import FGConv166
import FGConv167
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.FinalFine A344388.Fixed A344388.PackedTaylor A344388.High A344388.Low Real Finset
def tab156b168(k:ℕ):CutValues:=match k-156 with
| 0=> convLit156
| 1=> convLit157
| 2=> convLit158
| 3=> convLit159
| 4=> convLit160
| 5=> convLit161
| 6=> convLit162
| 7=> convLit163
| 8=> convLit164
| 9=> convLit165
| 10=> convLit166
| 11=> convLit167
| _=>convLit156
theorem tab156b168ok (k:ℕ)(l:156≤k)(r:k<168):tab156b168 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 interval_cases k
 · exact convOk156.symm
 · exact convOk157.symm
 · exact convOk158.symm
 · exact convOk159.symm
 · exact convOk160.symm
 · exact convOk161.symm
 · exact convOk162.symm
 · exact convOk163.symm
 · exact convOk164.symm
 · exact convOk165.symm
 · exact convOk166.symm
 · exact convOk167.symm
#print axioms tab156b168ok
end A344388.FineRun
