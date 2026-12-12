import EData
import Analytic818

namespace A344388.EndToEnd
open PackedTaylor Finset
inductive Direction | pl | ph | ml | mh deriving DecidableEq,Repr
def onA (d:Direction)(x:LI):ℕ:=
 match d with
 | .pl=>x.l.toNat | .ph=>x.h.toNat | .ml=>(-x.h).toNat | .mh=>(-x.l).toNat
def onH (d:Direction)(x:LI):ℕ:=
 match d with
 | .pl | .ml => x.l.toNat
 | .ph | .mh => x.h.toNat
def actualA (d:Direction)(k:ℕ):ℕ→ℕ:=
 match d with
 | .pl=>pl k | .ph=>ph k | .ml=>ml k | .mh=>mh k
def actualH (d:Direction):ℕ→ℕ:=
 match d with
 | .pl | .ml => hl
 | .ph | .mh => hh
def pick (k:ℕ)(x:LI×LI):LI:=PackingLeaf.mult x.1 (PackingLeaf.pw x.2 (2*k))
def XA (xs:List (List (LI×LI)))(k:ℕ)(d:Direction):List ℕ:=xs.flatten.map (fun x=>onA d (pick k x))
def XH (ys:List (List LI))(d:Direction):List ℕ:=(ys.flatten.map (onH d)).reverse
lemma leafPow (z:LI)(n:ℕ):leafBox (PackingLeaf.pw z n)=pw (leafBox z) n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>
   change Fixed.mult E (leafBox z) (leafBox (PackingLeaf.pw z n))=_
   rw [ih];rfl
lemma XA_len (xs)(ha:Matches Adata recA 0 1293 xs)(k d):(XA xs k d).length=1293:=by
 simpa only [XA,List.length_map] using matches_len ha
lemma XH_len (ys)(ha:Matches iH recH 0 2110 ys)(d):(XH ys d).length=2110:=by
 simpa only [XH,List.length_reverse,List.length_map] using matches_len ha
lemma XA_at (xs)(ha:Matches Adata recA 0 1293 xs)(k d)(j:ℕ)(hj:j<1293):
 (XA xs k d)[j]! =actualA d k j:=by
 have h:=matches_at ha j hj
 have h1: j<(XA xs k d).length:=by rw [XA_len _ ha];exact hj
 rw [getElem!_pos (XA xs k d) j h1]
 let x:LI×LI:=(xs.flatten[j]'(by rw [matches_len ha];exact hj))
 have eq:AA k j=leafBox (pick k x):=by
   unfold AA;rw [h]
   change Fixed.mult E (leafBox x.1) (pw (leafBox x.2) (2*k))=_
   rw [←leafPow];rfl
 cases d <;> simp only [XA,List.getElem_map,actualA,onA,pl,ph,ml,mh,eq,leafBox,x]
lemma XH_at (ys)(hy:Matches iH recH 0 2110 ys)(d)(j:ℕ)(hj:j<2110):
 (XH ys d)[j]! =actualH d j:=by
 have n:=matches_len hy
 have h:=matches_at hy (2109-j) (by omega)
 have h1: j<(XH ys d).length:=by rw [XH_len _ hy];exact hj
 rw [getElem!_pos (XH ys d) j h1]
 have e:2109-(2109-j)=j:=by omega
 unfold iH at h
 rw [e] at h
 have g:HH j= _:=(congrArg Prod.fst h)
 cases d <;> simp only [XH,List.getElem_reverse,List.length_map,n,List.getElem_map,actualH,hl,hh,g,recH,onH,leafBox]
lemma posH_agree (ys)(hy:Matches iH recH 0 2110 ys)
 (nn:ys.flatten.all (fun x=> decide (0≤x.l))=true):
 ∀w<2110,(Hdata (-4024) 818 w).2=true ∧ 0≤(HH w).lo:=by
 intro w hw
 have n:=matches_len hy
 have h:=matches_at hy (2109-w) (by omega)
 unfold iH at h
 rw [show 2109-(2109-w)=w by omega] at h
 change (Hdata (-4024) 818 w).2=true ∧ 0≤(Hdata (-4024) 818 w).1.lo
 rw [h];constructor
 · rfl
 · exact of_decide_eq_true (List.all_eq_true.mp nn _ (List.getElem_mem _))
lemma posA_agree (xs)(ha:Matches Adata recA 0 1293 xs):
 ∀j<1293,(Adata j).2.2=true:=by
 intro j hj
 rw [matches_at ha j hj];rfl
lemma sum_idx (ls:List ℕ):ls.sum=∑j∈range ls.length,ls[j]!:=by
 induction ls with
 | nil=>simp
 | cons a l ih=>
   rw [List.length_cons,sum_range_succ']
   simp only [List.sum_cons,List.getElem!_cons_zero,List.getElem!_cons_succ,ih]
   omega
lemma XA_sum (xs)(ha:Matches Adata recA 0 1293 xs)(k d):
 (XA xs k d).sum=∑j∈range 1293,actualA d k j:=by
 rw [sum_idx,XA_len _ ha]
 apply sum_congr rfl;intro j hj;exact XA_at _ ha k d j (mem_range.mp hj)
lemma XH_sum (ys)(ha:Matches iH recH 0 2110 ys)(d):
 (XH ys d).sum=∑j∈range 2110,actualH d j:=by
 rw [sum_idx,XH_len _ ha]
 apply sum_congr rfl;intro j hj;exact XH_at _ ha d j (mem_range.mp hj)
end A344388.EndToEnd
namespace A344388.EndToEnd
open PackedTaylor Finset
def di:Direction→Nat
 | .pl => 0
 | .ph => 1
 | .ml => 2
 | .mh => 3
def hi:Direction→Nat
 | .pl | .ml => 0
 | .ph | .mh => 1
def astat (x:List (LI×LI))(k:ℕ)(d:Direction):Nat×Nat:=(PackingLeaf.leafA x k)[di d]!
def hstat (x:List LI)(d:Direction):Nat×Nat:=(PackingLeaf.leafH x)[hi d]!
lemma astat_eq (xs:List (LI×LI))(k:ℕ)(d:Direction):
 astat xs k d=PackingLeaf.packSum (xs.map (fun x=>onA d (pick k x))):=by
 cases d <;> simp [astat,PackingLeaf.leafA,di,onA,pick,List.map_map,Function.comp_def]
lemma hstat_eq (xs:List LI)(d:Direction):
 hstat xs d=PackingLeaf.packSum (xs.map (onH d)):=by
 cases d <;> rfl
def assemble (v:List (ℕ×ℕ)):ℕ×ℕ:=(PackingLeaf.stack (v.map Prod.fst) 5376,(v.map Prod.snd).sum)
def goodWidth (xs:List (List α)):=∀j,j+1<xs.length→(xs[j]!).length=32
lemma width_map (xs:List (List α))(f:α→β)(hw:goodWidth xs):
 goodWidth (xs.map (List.map f)):=by
 intro j hj
 have h:j<xs.length:=by simp at hj;omega
 rw [getElem!_pos (xs.map (List.map f)) j (by simpa using h),List.getElem_map,List.length_map]
 simpa [getElem!_pos xs j h] using hw j (by simpa using hj)
lemma assemble_raw (xs:List (List α))(f:α→ℕ)(h:goodWidth xs):
 assemble (xs.map (fun x=>PackingLeaf.packSum (x.map f)))=
   (pkN (xs.flatten.map f).toArray,(xs.flatten.map f).sum):=by
 let ys:=xs.map (List.map f)
 have w:goodWidth ys:=width_map xs f h
 have r:=PackingLeaf.stack_correct ys 32 w
 have s:=PackingLeaf.mass_correct ys
 rw [List.map_flatten]
 apply Prod.ext
 · simpa only [assemble,ys,List.map_map,Function.comp_def,show dg*32=5376 by decide +kernel] using r
 · simpa only [assemble,ys,List.map_map,Function.comp_def] using s
lemma assemble_A (xs)(k d)(h:goodWidth xs):
 assemble (xs.map (fun x=>astat x k d))=(pkN (XA xs k d).toArray,(XA xs k d).sum):=by
 simpa only [astat_eq,XA] using assemble_raw xs (fun x=>onA d (pick k x)) h
lemma assemble_H (xs)(d)(h:goodWidth xs):
 assemble (xs.map (fun x=>hstat x d))=(pkN (XH xs d).toArray.reverse,(XH xs d).sum):=by
 have eq (l:List ℕ):l.reverse.toArray.reverse=l.toArray:=by apply Array.toList_inj.mp;simp
 simpa only [hstat_eq,XH,List.sum_reverse,eq] using assemble_raw xs (onH d) h
theorem dot_actual (xs ys) (ha:Matches Adata recA 0 1293 xs)(hy:Matches iH recH 0 2110 ys)
 (k p:ℕ)(d:Direction):
 Kronecker.dot (fun j=>(XA xs k d).toArray[j]!) (fun w=>(XH ys d).toArray[w]!) (XA xs k d).toArray.size 818 p (2^dg)
 =Kronecker.dot (actualA d k) (actualH d) 1293 818 p (2^dg):=by
 rw [List.size_toArray,XA_len _ ha]
 unfold Kronecker.dot
 have a: (∑j∈range 1293,(XA xs k d).toArray[j]!*(2^dg)^j) =
    ∑j∈range 1293,actualA d k j*(2^dg)^j:=by
   apply sum_congr rfl;intro j hj
   simp [XA_at xs ha k d j (mem_range.mp hj)]
 have h: (∑w∈range (1293+818-1),(XH ys d).toArray[w]!*(2^dg)^(1293+818-2-w))=
    ∑w∈range (1293+818-1),actualH d w*(2^dg)^(1293+818-2-w):=by
   apply sum_congr rfl;intro w hw
   simp [XH_at ys hy d w (mem_range.mp hw)]
 rw [a,h]
end A344388.EndToEnd
