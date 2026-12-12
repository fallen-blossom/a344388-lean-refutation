import FGHEnd8
import FGConv132
import FGConv133
import FGConv134
import FGConv135
import FGConv136
import FGConv137
import FGConv138
import FGConv139
import FGConv140
import FGConv141
import FGConv142
import FGConv143
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.FinalFine A344388.Fixed A344388.PackedTaylor A344388.High A344388.Low Real Finset
def tab132b144(k:ℕ):CutValues:=match k-132 with
| 0=> convLit132
| 1=> convLit133
| 2=> convLit134
| 3=> convLit135
| 4=> convLit136
| 5=> convLit137
| 6=> convLit138
| 7=> convLit139
| 8=> convLit140
| 9=> convLit141
| 10=> convLit142
| 11=> convLit143
| _=>convLit132
theorem tab132b144ok (k:ℕ)(l:132≤k)(r:k<144):tab132b144 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 interval_cases k
 · exact convOk132.symm
 · exact convOk133.symm
 · exact convOk134.symm
 · exact convOk135.symm
 · exact convOk136.symm
 · exact convOk137.symm
 · exact convOk138.symm
 · exact convOk139.symm
 · exact convOk140.symm
 · exact convOk141.symm
 · exact convOk142.symm
 · exact convOk143.symm
#print axioms tab132b144ok
end A344388.FineRun
