import FGHEnd8
import FGConv144
import FGConv145
import FGConv146
import FGConv147
import FGConv148
import FGConv149
import FGConv150
import FGConv151
import FGConv152
import FGConv153
import FGConv154
import FGConv155
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.FinalFine A344388.Fixed A344388.PackedTaylor A344388.High A344388.Low Real Finset
def tab144b156(k:ℕ):CutValues:=match k-144 with
| 0=> convLit144
| 1=> convLit145
| 2=> convLit146
| 3=> convLit147
| 4=> convLit148
| 5=> convLit149
| 6=> convLit150
| 7=> convLit151
| 8=> convLit152
| 9=> convLit153
| 10=> convLit154
| 11=> convLit155
| _=>convLit144
theorem tab144b156ok (k:ℕ)(l:144≤k)(r:k<156):tab144b156 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 interval_cases k
 · exact convOk144.symm
 · exact convOk145.symm
 · exact convOk146.symm
 · exact convOk147.symm
 · exact convOk148.symm
 · exact convOk149.symm
 · exact convOk150.symm
 · exact convOk151.symm
 · exact convOk152.symm
 · exact convOk153.symm
 · exact convOk154.symm
 · exact convOk155.symm
#print axioms tab144b156ok
end A344388.FineRun
