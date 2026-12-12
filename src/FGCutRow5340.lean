import FGHEnd8
import FGConv240
import FGConv241
import FGConv242
import FGConv243
import FGConv244
import FGConv245
import FGConv246
import FGConv247
import FGConv248
import FGConv249
import FGConv250
import FGConv251
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.FinalFine A344388.Fixed A344388.PackedTaylor A344388.High A344388.Low Real Finset
def tab240b252(k:ℕ):CutValues:=match k-240 with
| 0=> convLit240
| 1=> convLit241
| 2=> convLit242
| 3=> convLit243
| 4=> convLit244
| 5=> convLit245
| 6=> convLit246
| 7=> convLit247
| 8=> convLit248
| 9=> convLit249
| 10=> convLit250
| 11=> convLit251
| _=>convLit240
theorem tab240b252ok (k:ℕ)(l:240≤k)(r:k<252):tab240b252 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 interval_cases k
 · exact convOk240.symm
 · exact convOk241.symm
 · exact convOk242.symm
 · exact convOk243.symm
 · exact convOk244.symm
 · exact convOk245.symm
 · exact convOk246.symm
 · exact convOk247.symm
 · exact convOk248.symm
 · exact convOk249.symm
 · exact convOk250.symm
 · exact convOk251.symm
#print axioms tab240b252ok
end A344388.FineRun
