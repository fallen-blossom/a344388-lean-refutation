import FGHEnd8
import FGConv24
import FGConv25
import FGConv26
import FGConv27
import FGConv28
import FGConv29
import FGConv30
import FGConv31
import FGConv32
import FGConv33
import FGConv34
import FGConv35
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.FinalFine A344388.Fixed A344388.PackedTaylor A344388.High A344388.Low Real Finset
def tab24b36(k:ℕ):CutValues:=match k-24 with
| 0=> convLit24
| 1=> convLit25
| 2=> convLit26
| 3=> convLit27
| 4=> convLit28
| 5=> convLit29
| 6=> convLit30
| 7=> convLit31
| 8=> convLit32
| 9=> convLit33
| 10=> convLit34
| 11=> convLit35
| _=>convLit24
theorem tab24b36ok (k:ℕ)(l:24≤k)(r:k<36):tab24b36 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 interval_cases k
 · exact convOk24.symm
 · exact convOk25.symm
 · exact convOk26.symm
 · exact convOk27.symm
 · exact convOk28.symm
 · exact convOk29.symm
 · exact convOk30.symm
 · exact convOk31.symm
 · exact convOk32.symm
 · exact convOk33.symm
 · exact convOk34.symm
 · exact convOk35.symm
#print axioms tab24b36ok
end A344388.FineRun
