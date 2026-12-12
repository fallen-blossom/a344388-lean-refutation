import FGHEnd8
import FGConv36
import FGConv37
import FGConv38
import FGConv39
import FGConv40
import FGConv41
import FGConv42
import FGConv43
import FGConv44
import FGConv45
import FGConv46
import FGConv47
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.FinalFine A344388.Fixed A344388.PackedTaylor A344388.High A344388.Low Real Finset
def tab36b48(k:ℕ):CutValues:=match k-36 with
| 0=> convLit36
| 1=> convLit37
| 2=> convLit38
| 3=> convLit39
| 4=> convLit40
| 5=> convLit41
| 6=> convLit42
| 7=> convLit43
| 8=> convLit44
| 9=> convLit45
| 10=> convLit46
| 11=> convLit47
| _=>convLit36
theorem tab36b48ok (k:ℕ)(l:36≤k)(r:k<48):tab36b48 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 interval_cases k
 · exact convOk36.symm
 · exact convOk37.symm
 · exact convOk38.symm
 · exact convOk39.symm
 · exact convOk40.symm
 · exact convOk41.symm
 · exact convOk42.symm
 · exact convOk43.symm
 · exact convOk44.symm
 · exact convOk45.symm
 · exact convOk46.symm
 · exact convOk47.symm
#print axioms tab36b48ok
end A344388.FineRun
