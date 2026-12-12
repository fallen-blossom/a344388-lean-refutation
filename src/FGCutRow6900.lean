import FGHEnd8
import FGCutRow6100
import FGCutRow6112
import FGCutRow6124
import FGCutRow6136
import FGCutRow6148
import FGCutRow6160
import FGCutRow6172
import FGCutRow6184
import FGCutRow6196
import FGCutRow6208
import FGCutRow6220
import FGCutRow6232
import FGCutRow6244
import FGCutRow6256
import FGCutRow6268
import FGCutRow6280
import FGCutRow6292
import FGCutRow6304
import FGCutRow6316
import FGCutRow6328
import FGCutRow6340
import FGCutRow6352
import FGCutRow6364
import FGCutRow6376
import FGCutRow6388
import FGCutRow6400
import FGCutRow6412
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
namespace A344388.FineRun
def fastnode12b36(k:ℕ):CutValues:=if k<24 then fasttab12b24 k else fasttab24b36 k
def fastnode0b36(k:ℕ):CutValues:=if k<12 then fasttab0b12 k else fastnode12b36 k
def fastnode48b72(k:ℕ):CutValues:=if k<60 then fasttab48b60 k else fasttab60b72 k
def fastnode36b72(k:ℕ):CutValues:=if k<48 then fasttab36b48 k else fastnode48b72 k
def fastnode0b72(k:ℕ):CutValues:=if k<36 then fastnode0b36 k else fastnode36b72 k
def fastnode84b108(k:ℕ):CutValues:=if k<96 then fasttab84b96 k else fasttab96b108 k
def fastnode72b108(k:ℕ):CutValues:=if k<84 then fasttab72b84 k else fastnode84b108 k
def fastnode108b132(k:ℕ):CutValues:=if k<120 then fasttab108b120 k else fasttab120b132 k
def fastnode132b156(k:ℕ):CutValues:=if k<144 then fasttab132b144 k else fasttab144b156 k
def fastnode108b156(k:ℕ):CutValues:=if k<132 then fastnode108b132 k else fastnode132b156 k
def fastnode72b156(k:ℕ):CutValues:=if k<108 then fastnode72b108 k else fastnode108b156 k
def fastnode0b156(k:ℕ):CutValues:=if k<72 then fastnode0b72 k else fastnode72b156 k
def fastnode168b192(k:ℕ):CutValues:=if k<180 then fasttab168b180 k else fasttab180b192 k
def fastnode156b192(k:ℕ):CutValues:=if k<168 then fasttab156b168 k else fastnode168b192 k
def fastnode192b216(k:ℕ):CutValues:=if k<204 then fasttab192b204 k else fasttab204b216 k
def fastnode216b240(k:ℕ):CutValues:=if k<228 then fasttab216b228 k else fasttab228b240 k
def fastnode192b240(k:ℕ):CutValues:=if k<216 then fastnode192b216 k else fastnode216b240 k
def fastnode156b240(k:ℕ):CutValues:=if k<192 then fastnode156b192 k else fastnode192b240 k
def fastnode252b276(k:ℕ):CutValues:=if k<264 then fasttab252b264 k else fasttab264b276 k
def fastnode240b276(k:ℕ):CutValues:=if k<252 then fasttab240b252 k else fastnode252b276 k
def fastnode276b300(k:ℕ):CutValues:=if k<288 then fasttab276b288 k else fasttab288b300 k
def fastnode300b319(k:ℕ):CutValues:=if k<312 then fasttab300b312 k else fasttab312b319 k
def fastnode276b319(k:ℕ):CutValues:=if k<300 then fastnode276b300 k else fastnode300b319 k
def fastnode240b319(k:ℕ):CutValues:=if k<276 then fastnode240b276 k else fastnode276b319 k
def fastnode156b319(k:ℕ):CutValues:=if k<240 then fastnode156b240 k else fastnode240b319 k
def fastnode0b319(k:ℕ):CutValues:=if k<156 then fastnode0b156 k else fastnode156b319 k
def trialFull:=fastnode0b319
def gateCap (p:ℕ):ℕ := if p≤400 then 14 else if p≤750 then 77 else if p≤835 then 166 else 319
def allFastGate (p:ℕ):Bool:=gPass (fastVacc allFYJActual allHYGActual trialFull p (gateCap p))
end A344388.FineRun
