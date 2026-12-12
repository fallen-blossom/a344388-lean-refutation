import FGCutRow100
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
import FGConv12
import FGConv13
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace A344388.FineRun
open A344388.FinalFine Fixed PackedTaylor High Low Real Finset
def firstVec : ℕ → CutValues
| 0=>convLit0
| 1=>convLit1
| 2=>convLit2
| 3=>convLit3
| 4=>convLit4
| 5=>convLit5
| 6=>convLit6
| 7=>convLit7
| 8=>convLit8
| 9=>convLit9
| 10=>convLit10
| 11=>convLit11
| 12=>convLit12
| 13=>convLit13
| _ => convLit0

theorem firstVecValid (p:ℕ)(hp:p≤400)(k:ℕ)(hk:k<335)(z:hit k (p+4096)):
 firstVec k = sliceC k (assess allFYJActual k (pkh allHYGActual 0) (pkh allHYGActual 1)):=by
 have L:lpBand k≤p+4096:=z.1
 have sep:4496<lpBand 14:=by decide +kernel
 have sk:k<14:=by by_contra! bad;have u:=(mon bad hk).1;omega
 rw[numEq0,numEq1]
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
 · exact convOk12.symm
 · exact convOk13.symm

def firstGate (p:ℕ):Bool:=gPass (vacc allFYJActual allHYGActual firstVec p)
theorem firstPoint (p:ℕ)(hp:p≤400)(gp:firstGate p=true):
 |(∑j∈range 5085,fineW j*realData (param (iFine p)) normG (fineV j))-
 Kreal hr (exp (param (iFine p)))-lbda|≤503/10^11:=
 vectorKernelRow _ (fun j hj=>allFYJActualOK j (Nat.zero_le _) hj) _ (fun w hw=>allHYGActualOK w (Nat.zero_le _) hw)
 firstVec EndToEnd.realHrCap p (by omega) (firstVecValid p hp) gp
theorem point400Gate : firstGate 400=true:=by exact anchorGate
theorem exactFine400 :
 |(∑j∈range 5085,fineW j*realData (param (iFine 400)) normG (fineV j))-
 Kreal hr (exp (param (iFine 400)))-lbda|≤503/10^11:=firstPoint 400 (by omega) point400Gate
#print axioms exactFine400
end A344388.FineRun
