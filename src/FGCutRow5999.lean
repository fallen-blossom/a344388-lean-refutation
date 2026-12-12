import FXQuickVacc
import FGCutRow5100
import FGCutRow5112
import FGCutRow5124
import FGCutRow5136
import FGCutRow5148
import FGCutRow5160
import FGCutRow5172
import FGCutRow5184
import FGCutRow5196
import FGCutRow5208
import FGCutRow5220
import FGCutRow5232
import FGCutRow5244
import FGCutRow5256
import FGCutRow5268
import FGCutRow5280
import FGCutRow5292
import FGCutRow5304
import FGCutRow5316
import FGCutRow5328
import FGCutRow5340
import FGCutRow5352
import FGCutRow5364
import FGCutRow5376
import FGCutRow5388
import FGCutRow5400
import FGCutRow5412
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
open A344388.FinalFine A344388.Fixed A344388.PackedTaylor A344388.High A344388.Low Real Finset
def node12b36(k:ℕ):CutValues:=if k<24 then tab12b24 k else tab24b36 k
theorem node12b36ok (k:ℕ)(l:12≤k)(r:k<36):node12b36 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 unfold node12b36;split
 · exact tab12b24ok k l (by omega)
 · exact tab24b36ok k (by omega) r
def node0b36(k:ℕ):CutValues:=if k<12 then tab0b12 k else node12b36 k
theorem node0b36ok (k:ℕ)(l:0≤k)(r:k<36):node0b36 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 unfold node0b36;split
 · exact tab0b12ok k l (by omega)
 · exact node12b36ok k (by omega) r
def node48b72(k:ℕ):CutValues:=if k<60 then tab48b60 k else tab60b72 k
theorem node48b72ok (k:ℕ)(l:48≤k)(r:k<72):node48b72 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 unfold node48b72;split
 · exact tab48b60ok k l (by omega)
 · exact tab60b72ok k (by omega) r
def node36b72(k:ℕ):CutValues:=if k<48 then tab36b48 k else node48b72 k
theorem node36b72ok (k:ℕ)(l:36≤k)(r:k<72):node36b72 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 unfold node36b72;split
 · exact tab36b48ok k l (by omega)
 · exact node48b72ok k (by omega) r
def node0b72(k:ℕ):CutValues:=if k<36 then node0b36 k else node36b72 k
theorem node0b72ok (k:ℕ)(l:0≤k)(r:k<72):node0b72 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 unfold node0b72;split
 · exact node0b36ok k l (by omega)
 · exact node36b72ok k (by omega) r
def node84b108(k:ℕ):CutValues:=if k<96 then tab84b96 k else tab96b108 k
theorem node84b108ok (k:ℕ)(l:84≤k)(r:k<108):node84b108 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 unfold node84b108;split
 · exact tab84b96ok k l (by omega)
 · exact tab96b108ok k (by omega) r
def node72b108(k:ℕ):CutValues:=if k<84 then tab72b84 k else node84b108 k
theorem node72b108ok (k:ℕ)(l:72≤k)(r:k<108):node72b108 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 unfold node72b108;split
 · exact tab72b84ok k l (by omega)
 · exact node84b108ok k (by omega) r
def node108b132(k:ℕ):CutValues:=if k<120 then tab108b120 k else tab120b132 k
theorem node108b132ok (k:ℕ)(l:108≤k)(r:k<132):node108b132 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 unfold node108b132;split
 · exact tab108b120ok k l (by omega)
 · exact tab120b132ok k (by omega) r
def node132b156(k:ℕ):CutValues:=if k<144 then tab132b144 k else tab144b156 k
theorem node132b156ok (k:ℕ)(l:132≤k)(r:k<156):node132b156 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 unfold node132b156;split
 · exact tab132b144ok k l (by omega)
 · exact tab144b156ok k (by omega) r
def node108b156(k:ℕ):CutValues:=if k<132 then node108b132 k else node132b156 k
theorem node108b156ok (k:ℕ)(l:108≤k)(r:k<156):node108b156 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 unfold node108b156;split
 · exact node108b132ok k l (by omega)
 · exact node132b156ok k (by omega) r
def node72b156(k:ℕ):CutValues:=if k<108 then node72b108 k else node108b156 k
theorem node72b156ok (k:ℕ)(l:72≤k)(r:k<156):node72b156 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 unfold node72b156;split
 · exact node72b108ok k l (by omega)
 · exact node108b156ok k (by omega) r
def node0b156(k:ℕ):CutValues:=if k<72 then node0b72 k else node72b156 k
theorem node0b156ok (k:ℕ)(l:0≤k)(r:k<156):node0b156 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 unfold node0b156;split
 · exact node0b72ok k l (by omega)
 · exact node72b156ok k (by omega) r
def node168b192(k:ℕ):CutValues:=if k<180 then tab168b180 k else tab180b192 k
theorem node168b192ok (k:ℕ)(l:168≤k)(r:k<192):node168b192 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 unfold node168b192;split
 · exact tab168b180ok k l (by omega)
 · exact tab180b192ok k (by omega) r
def node156b192(k:ℕ):CutValues:=if k<168 then tab156b168 k else node168b192 k
theorem node156b192ok (k:ℕ)(l:156≤k)(r:k<192):node156b192 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 unfold node156b192;split
 · exact tab156b168ok k l (by omega)
 · exact node168b192ok k (by omega) r
def node192b216(k:ℕ):CutValues:=if k<204 then tab192b204 k else tab204b216 k
theorem node192b216ok (k:ℕ)(l:192≤k)(r:k<216):node192b216 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 unfold node192b216;split
 · exact tab192b204ok k l (by omega)
 · exact tab204b216ok k (by omega) r
def node216b240(k:ℕ):CutValues:=if k<228 then tab216b228 k else tab228b240 k
theorem node216b240ok (k:ℕ)(l:216≤k)(r:k<240):node216b240 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 unfold node216b240;split
 · exact tab216b228ok k l (by omega)
 · exact tab228b240ok k (by omega) r
def node192b240(k:ℕ):CutValues:=if k<216 then node192b216 k else node216b240 k
theorem node192b240ok (k:ℕ)(l:192≤k)(r:k<240):node192b240 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 unfold node192b240;split
 · exact node192b216ok k l (by omega)
 · exact node216b240ok k (by omega) r
def node156b240(k:ℕ):CutValues:=if k<192 then node156b192 k else node192b240 k
theorem node156b240ok (k:ℕ)(l:156≤k)(r:k<240):node156b240 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 unfold node156b240;split
 · exact node156b192ok k l (by omega)
 · exact node192b240ok k (by omega) r
def node252b276(k:ℕ):CutValues:=if k<264 then tab252b264 k else tab264b276 k
theorem node252b276ok (k:ℕ)(l:252≤k)(r:k<276):node252b276 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 unfold node252b276;split
 · exact tab252b264ok k l (by omega)
 · exact tab264b276ok k (by omega) r
def node240b276(k:ℕ):CutValues:=if k<252 then tab240b252 k else node252b276 k
theorem node240b276ok (k:ℕ)(l:240≤k)(r:k<276):node240b276 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 unfold node240b276;split
 · exact tab240b252ok k l (by omega)
 · exact node252b276ok k (by omega) r
def node276b300(k:ℕ):CutValues:=if k<288 then tab276b288 k else tab288b300 k
theorem node276b300ok (k:ℕ)(l:276≤k)(r:k<300):node276b300 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 unfold node276b300;split
 · exact tab276b288ok k l (by omega)
 · exact tab288b300ok k (by omega) r
def node300b319(k:ℕ):CutValues:=if k<312 then tab300b312 k else tab312b319 k
theorem node300b319ok (k:ℕ)(l:300≤k)(r:k<319):node300b319 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 unfold node300b319;split
 · exact tab300b312ok k l (by omega)
 · exact tab312b319ok k (by omega) r
def node276b319(k:ℕ):CutValues:=if k<300 then node276b300 k else node300b319 k
theorem node276b319ok (k:ℕ)(l:276≤k)(r:k<319):node276b319 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 unfold node276b319;split
 · exact node276b300ok k l (by omega)
 · exact node300b319ok k (by omega) r
def node240b319(k:ℕ):CutValues:=if k<276 then node240b276 k else node276b319 k
theorem node240b319ok (k:ℕ)(l:240≤k)(r:k<319):node240b319 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 unfold node240b319;split
 · exact node240b276ok k l (by omega)
 · exact node276b319ok k (by omega) r
def node156b319(k:ℕ):CutValues:=if k<240 then node156b240 k else node240b319 k
theorem node156b319ok (k:ℕ)(l:156≤k)(r:k<319):node156b319 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 unfold node156b319;split
 · exact node156b240ok k l (by omega)
 · exact node240b319ok k (by omega) r
def node0b319(k:ℕ):CutValues:=if k<156 then node0b156 k else node156b319 k
theorem node0b319ok (k:ℕ)(l:0≤k)(r:k<319):node0b319 k=sliceC k (assess allFYJActual k numH0 numH1):=by
 unfold node0b319;split
 · exact node0b156ok k l (by omega)
 · exact node156b319ok k (by omega) r
def wholeVec:= node0b319
def gaussCap (p:ℕ):ℕ := if p≤400 then 14 else if p≤750 then 77 else if p≤835 then 166 else 319
theorem capCorrect (p:ℕ)(hp:p<897):gaussCap p<335 ∧ p+4096<lpBand (gaussCap p):=by
 have h1:4496<lpBand 14:=by decide +kernel
 have h2:4846<lpBand 77:=by decide +kernel
 have h3:4931<lpBand 166:=by decide +kernel
 have h4:4992<lpBand 319:=by decide +kernel
 unfold gaussCap;split_ifs <;> omega
def wholeGate (p:ℕ):Bool:=gPass (fastVacc allFYJActual allHYGActual wholeVec p (gaussCap p))
theorem wholePoint (p:ℕ)(hp:p<897)(g:wholeGate p=true):
 |(∑j∈range 5085,fineW j*realData (param (iFine p)) normG (fineV j))-
 Kreal hr (exp (param (iFine p)))-lbda|≤503/10^11:=by
 apply vectorKernelRow allFYJActual (fun j hj=>allFYJActualOK j (Nat.zero_le _) hj) allHYGActual (fun w hw=>allHYGActualOK w (Nat.zero_le _) hw) wholeVec EndToEnd.realHrCap p hp
 · intro k hk hit
   have m:lpBand k≤p+4096:=hit.1
   have h4:4992<lpBand 319:=by decide +kernel
   have kk:k<319:=by by_contra! bad;have t:=(mon bad hk).1;omega
   rw[numEq0,numEq1]
   exact node0b319ok k (Nat.zero_le _) kk
 · rw[fastVaccEq _ _ _ p (gaussCap p) (capCorrect p hp).1 (capCorrect p hp).2]
   exact g
#print axioms wholePoint
end A344388.FineRun
