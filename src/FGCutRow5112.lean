import FGHEnd8
import FGConv12
import FGConv13
import FGConv14
import FGConv15
import FGConv16
import FGConv17
import FGConv18
import FGConv19
import FGConv20
import FGConv21
import FGConv22
import FGConv23
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.FinalFine A344388.Fixed A344388.PackedTaylor A344388.High A344388.Low Real Finset
def tab12b24(k:ℕ):CutValues:=match k-12 with
| 0=> convLit12
| 1=> convLit13
| 2=> convLit14
| 3=> convLit15
| 4=> convLit16
| 5=> convLit17
| 6=> convLit18
| 7=> convLit19
| 8=> convLit20
| 9=> convLit21
| 10=> convLit22
| 11=> convLit23
| _=>convLit12
theorem tab12b24ok (k:ℕ)(l:12≤k)(r:k<24):tab12b24 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 interval_cases k
 · exact convOk12.symm
 · exact convOk13.symm
 · exact convOk14.symm
 · exact convOk15.symm
 · exact convOk16.symm
 · exact convOk17.symm
 · exact convOk18.symm
 · exact convOk19.symm
 · exact convOk20.symm
 · exact convOk21.symm
 · exact convOk22.symm
 · exact convOk23.symm
#print axioms tab12b24ok
end A344388.FineRun
