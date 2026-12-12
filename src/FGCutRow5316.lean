import FGHEnd8
import FGConv216
import FGConv217
import FGConv218
import FGConv219
import FGConv220
import FGConv221
import FGConv222
import FGConv223
import FGConv224
import FGConv225
import FGConv226
import FGConv227
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.FinalFine A344388.Fixed A344388.PackedTaylor A344388.High A344388.Low Real Finset
def tab216b228(k:ℕ):CutValues:=match k-216 with
| 0=> convLit216
| 1=> convLit217
| 2=> convLit218
| 3=> convLit219
| 4=> convLit220
| 5=> convLit221
| 6=> convLit222
| 7=> convLit223
| 8=> convLit224
| 9=> convLit225
| 10=> convLit226
| 11=> convLit227
| _=>convLit216
theorem tab216b228ok (k:ℕ)(l:216≤k)(r:k<228):tab216b228 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 interval_cases k
 · exact convOk216.symm
 · exact convOk217.symm
 · exact convOk218.symm
 · exact convOk219.symm
 · exact convOk220.symm
 · exact convOk221.symm
 · exact convOk222.symm
 · exact convOk223.symm
 · exact convOk224.symm
 · exact convOk225.symm
 · exact convOk226.symm
 · exact convOk227.symm
#print axioms tab216b228ok
end A344388.FineRun
