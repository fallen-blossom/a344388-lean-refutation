import FGHEnd8
import FGConv312
import FGConv313
import FGConv314
import FGConv315
import FGConv316
import FGConv317
import FGConv318
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.FinalFine A344388.Fixed A344388.PackedTaylor A344388.High A344388.Low Real Finset
def tab312b319(k:ℕ):CutValues:=match k-312 with
| 0=> convLit312
| 1=> convLit313
| 2=> convLit314
| 3=> convLit315
| 4=> convLit316
| 5=> convLit317
| 6=> convLit318
| _=>convLit312
theorem tab312b319ok (k:ℕ)(l:312≤k)(r:k<319):tab312b319 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 interval_cases k
 · exact convOk312.symm
 · exact convOk313.symm
 · exact convOk314.symm
 · exact convOk315.symm
 · exact convOk316.symm
 · exact convOk317.symm
 · exact convOk318.symm
#print axioms tab312b319ok
end A344388.FineRun
