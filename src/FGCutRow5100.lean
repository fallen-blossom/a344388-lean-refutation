import FGHEnd8
import FGConv0
import FGConv1
import FGConv2
import FGConv3
import FGConv4
import FGConv5
import FGConv6
import FGConv7
import FGConv8
import FGConv9
import FGConv10
import FGConv11
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.FinalFine A344388.Fixed A344388.PackedTaylor A344388.High A344388.Low Real Finset
def tab0b12(k:ℕ):CutValues:=match k-0 with
| 0=> convLit0
| 1=> convLit1
| 2=> convLit2
| 3=> convLit3
| 4=> convLit4
| 5=> convLit5
| 6=> convLit6
| 7=> convLit7
| 8=> convLit8
| 9=> convLit9
| 10=> convLit10
| 11=> convLit11
| _=>convLit0
theorem tab0b12ok (k:ℕ)(l:0≤k)(r:k<12):tab0b12 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 interval_cases k
 · exact convOk0.symm
 · exact convOk1.symm
 · exact convOk2.symm
 · exact convOk3.symm
 · exact convOk4.symm
 · exact convOk5.symm
 · exact convOk6.symm
 · exact convOk7.symm
 · exact convOk8.symm
 · exact convOk9.symm
 · exact convOk10.symm
 · exact convOk11.symm
#print axioms tab0b12ok
end A344388.FineRun
