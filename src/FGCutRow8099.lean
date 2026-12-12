import FGCutRow6900
import FGCutRow5999
import FGCutRow10500
import FGCutRow10512
import FGCutRow10524
import FGCutRow10536
import FGCutRow10548
import FGCutRow10560
import FGCutRow10572
import FGCutRow10584
import FGCutRow10596
import FGCutRow10608
import FGCutRow10620
import FGCutRow10632
import FGCutRow10644
import FGCutRow10656
import FGCutRow10668
import FGCutRow10680
import FGCutRow10692
import FGCutRow10704
import FGCutRow10716
import FGCutRow10728
import FGCutRow10740
import FGCutRow10752
import FGCutRow10764
import FGCutRow10776
import FGCutRow10788
import FGCutRow10800
import FGCutRow10812
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace A344388.FineRun
private theorem forkEq (A a B b:ℕ→CutValues)(r:ℕ)(ha:A=a)(hb:B=b):
 (fun k=>if k<r then A k else B k)=(fun k=>if k<r then a k else b k):=by rw[ha,hb]
theorem eqnode12b36:fastnode12b36=node12b36:=forkEq fasttab12b24 tab12b24 fasttab24b36 tab24b36 24 eqtab12b24 eqtab24b36
theorem eqnode0b36:fastnode0b36=node0b36:=forkEq fasttab0b12 tab0b12 fastnode12b36 node12b36 12 eqtab0b12 eqnode12b36
theorem eqnode48b72:fastnode48b72=node48b72:=forkEq fasttab48b60 tab48b60 fasttab60b72 tab60b72 60 eqtab48b60 eqtab60b72
theorem eqnode36b72:fastnode36b72=node36b72:=forkEq fasttab36b48 tab36b48 fastnode48b72 node48b72 48 eqtab36b48 eqnode48b72
theorem eqnode0b72:fastnode0b72=node0b72:=forkEq fastnode0b36 node0b36 fastnode36b72 node36b72 36 eqnode0b36 eqnode36b72
theorem eqnode84b108:fastnode84b108=node84b108:=forkEq fasttab84b96 tab84b96 fasttab96b108 tab96b108 96 eqtab84b96 eqtab96b108
theorem eqnode72b108:fastnode72b108=node72b108:=forkEq fasttab72b84 tab72b84 fastnode84b108 node84b108 84 eqtab72b84 eqnode84b108
theorem eqnode108b132:fastnode108b132=node108b132:=forkEq fasttab108b120 tab108b120 fasttab120b132 tab120b132 120 eqtab108b120 eqtab120b132
theorem eqnode132b156:fastnode132b156=node132b156:=forkEq fasttab132b144 tab132b144 fasttab144b156 tab144b156 144 eqtab132b144 eqtab144b156
theorem eqnode108b156:fastnode108b156=node108b156:=forkEq fastnode108b132 node108b132 fastnode132b156 node132b156 132 eqnode108b132 eqnode132b156
theorem eqnode72b156:fastnode72b156=node72b156:=forkEq fastnode72b108 node72b108 fastnode108b156 node108b156 108 eqnode72b108 eqnode108b156
theorem eqnode0b156:fastnode0b156=node0b156:=forkEq fastnode0b72 node0b72 fastnode72b156 node72b156 72 eqnode0b72 eqnode72b156
theorem eqnode168b192:fastnode168b192=node168b192:=forkEq fasttab168b180 tab168b180 fasttab180b192 tab180b192 180 eqtab168b180 eqtab180b192
theorem eqnode156b192:fastnode156b192=node156b192:=forkEq fasttab156b168 tab156b168 fastnode168b192 node168b192 168 eqtab156b168 eqnode168b192
theorem eqnode192b216:fastnode192b216=node192b216:=forkEq fasttab192b204 tab192b204 fasttab204b216 tab204b216 204 eqtab192b204 eqtab204b216
theorem eqnode216b240:fastnode216b240=node216b240:=forkEq fasttab216b228 tab216b228 fasttab228b240 tab228b240 228 eqtab216b228 eqtab228b240
theorem eqnode192b240:fastnode192b240=node192b240:=forkEq fastnode192b216 node192b216 fastnode216b240 node216b240 216 eqnode192b216 eqnode216b240
theorem eqnode156b240:fastnode156b240=node156b240:=forkEq fastnode156b192 node156b192 fastnode192b240 node192b240 192 eqnode156b192 eqnode192b240
theorem eqnode252b276:fastnode252b276=node252b276:=forkEq fasttab252b264 tab252b264 fasttab264b276 tab264b276 264 eqtab252b264 eqtab264b276
theorem eqnode240b276:fastnode240b276=node240b276:=forkEq fasttab240b252 tab240b252 fastnode252b276 node252b276 252 eqtab240b252 eqnode252b276
theorem eqnode276b300:fastnode276b300=node276b300:=forkEq fasttab276b288 tab276b288 fasttab288b300 tab288b300 288 eqtab276b288 eqtab288b300
theorem eqnode300b319:fastnode300b319=node300b319:=forkEq fasttab300b312 tab300b312 fasttab312b319 tab312b319 312 eqtab300b312 eqtab312b319
theorem eqnode276b319:fastnode276b319=node276b319:=forkEq fastnode276b300 node276b300 fastnode300b319 node300b319 300 eqnode276b300 eqnode300b319
theorem eqnode240b319:fastnode240b319=node240b319:=forkEq fastnode240b276 node240b276 fastnode276b319 node276b319 276 eqnode240b276 eqnode276b319
theorem eqnode156b319:fastnode156b319=node156b319:=forkEq fastnode156b240 node156b240 fastnode240b319 node240b319 240 eqnode156b240 eqnode240b319
theorem eqnode0b319:fastnode0b319=node0b319:=forkEq fastnode0b156 node0b156 fastnode156b319 node156b319 156 eqnode0b156 eqnode156b319
theorem fullIdentity (p:ℕ):allFastGate p=wholeGate p:=congrArg
 (fun v=>gPass (fastVacc allFYJActual allHYGActual v p (gateCap p))) eqnode0b319
#print axioms fullIdentity
end A344388.FineRun
