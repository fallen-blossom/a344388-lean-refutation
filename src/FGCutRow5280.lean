import FGHEnd8
import FGConv180
import FGConv181
import FGConv182
import FGConv183
import FGConv184
import FGConv185
import FGConv186
import FGConv187
import FGConv188
import FGConv189
import FGConv190
import FGConv191
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.FinalFine A344388.Fixed A344388.PackedTaylor A344388.High A344388.Low Real Finset
def tab180b192(k:ℕ):CutValues:=match k-180 with
| 0=> convLit180
| 1=> convLit181
| 2=> convLit182
| 3=> convLit183
| 4=> convLit184
| 5=> convLit185
| 6=> convLit186
| 7=> convLit187
| 8=> convLit188
| 9=> convLit189
| 10=> convLit190
| 11=> convLit191
| _=>convLit180
theorem tab180b192ok (k:ℕ)(l:180≤k)(r:k<192):tab180b192 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 interval_cases k
 · exact convOk180.symm
 · exact convOk181.symm
 · exact convOk182.symm
 · exact convOk183.symm
 · exact convOk184.symm
 · exact convOk185.symm
 · exact convOk186.symm
 · exact convOk187.symm
 · exact convOk188.symm
 · exact convOk189.symm
 · exact convOk190.symm
 · exact convOk191.symm
#print axioms tab180b192ok
end A344388.FineRun
