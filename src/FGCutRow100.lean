import FXQuickVacc
import FGHEnd8
import FSShared
import FGHEnd10
import FGHEnd11
import FGHEnd12
import FGHEnd13
import FGHEnd14
import FGHEnd15
import FGConv6
import FGConv7
import FGConv8
import FGConv9
import FGConv10
import FGConv11
import FGConv12
import FGConv13
set_option maxRecDepth 24000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
def trialVec : ℕ → CutValues
| 0=> trialLit0
| 1=> trialLit1
| 2=> trialLit2
| 3=> trialLit3
| 4=> trialLit4
| 5=> trialLit5
| 6=> convLit6
| 7=> convLit7
| 8=> convLit8
| 9=> convLit9
| 10=> convLit10
| 11=> convLit11
| 12=> convLit12
| 13=> convLit13
| _ => trialLit0
def trialGate (p:ℕ):Bool:=gPass (vacc allFYJActual allHYGActual trialVec p)
def fastGate (p:ℕ):Bool:=gPass (fastVacc allFYJActual allHYGActual trialVec p 14)
theorem fastToTrial (p:ℕ)(hp:p≤400)(g:fastGate p=true):trialGate p=true:=by
 have bd:4496<lpBand 14:=by decide +kernel
 unfold trialGate
 rw [fastVaccEq _ _ _ p 14 (by decide) (by omega)]
 exact g
theorem anchorFast:fastGate 400=true:=by decide +kernel
theorem anchorGate:trialGate 400=true:=fastToTrial 400 (by decide) anchorFast
#print axioms anchorGate
end A344388.FineRun
