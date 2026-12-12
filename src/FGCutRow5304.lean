import FGHEnd8
import FGConv204
import FGConv205
import FGConv206
import FGConv207
import FGConv208
import FGConv209
import FGConv210
import FGConv211
import FGConv212
import FGConv213
import FGConv214
import FGConv215
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.FinalFine A344388.Fixed A344388.PackedTaylor A344388.High A344388.Low Real Finset
def tab204b216(k:ℕ):CutValues:=match k-204 with
| 0=> convLit204
| 1=> convLit205
| 2=> convLit206
| 3=> convLit207
| 4=> convLit208
| 5=> convLit209
| 6=> convLit210
| 7=> convLit211
| 8=> convLit212
| 9=> convLit213
| 10=> convLit214
| 11=> convLit215
| _=>convLit204
theorem tab204b216ok (k:ℕ)(l:204≤k)(r:k<216):tab204b216 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 interval_cases k
 · exact convOk204.symm
 · exact convOk205.symm
 · exact convOk206.symm
 · exact convOk207.symm
 · exact convOk208.symm
 · exact convOk209.symm
 · exact convOk210.symm
 · exact convOk211.symm
 · exact convOk212.symm
 · exact convOk213.symm
 · exact convOk214.symm
 · exact convOk215.symm
#print axioms tab204b216ok
end A344388.FineRun
