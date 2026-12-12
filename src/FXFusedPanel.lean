import FXBasisIntegral
import Mathlib.Algebra.BigOperators.Intervals
open Finset
namespace A344388.InnerMoment
open A344388.Tabulate A344388.Fixed A344388.Cert A344388.Separable A344388.LagrangeMesh
noncomputable section
lemma flip_three {A B C:Type*}(a:Finset A)(b:Finset B)(c:Finset C)(g:A→B→C→ℝ):
 (∑i∈a,∑j∈b,∑k∈c,g i j k) = ∑k∈c,∑j∈b,∑i∈a,g i j k:=by
 calc
  _=∑j∈b,∑i∈a,∑k∈c,g i j k:=Finset.sum_comm
  _=∑j∈b,∑k∈c,∑i∈a,g i j k:=by apply sum_congr rfl;intros;exact sum_comm
  _=_:=sum_comm
lemma recover (N j k:ℕ) (a:ℝ):
 (∑i∈range N,if i+k=j then a else 0)=(if k≤j ∧ j-k<N then a else 0):=by
 by_cases h:k≤j ∧ j-k<N
 · rw [if_pos h]
   have hr:j-k∈range N:=mem_range.mpr h.2
   rw [sum_eq_single (j-k) (fun b _ hb=>if_neg (by omega)) (fun hbad=>(hbad hr).elim),if_pos (by omega)]
 · rw[if_neg h];apply sum_eq_zero;intro i hi;rw[mem_range] at hi;rw[if_neg (by omega)]
theorem fuse (N:ℕ)(f:ℕ→ℝ):
 (∑i∈range N,∑k∈range 30,(nums[k]!:ℝ)*f (i+k))=
 ∑j∈range (N+29),(wInt N j:ℝ)*f j:=by
 let g:=fun (i k j:ℕ)=>if i+k=j then (nums[k]!:ℝ)*f j else 0
 calc
  _=∑i∈range N,∑k∈range 30,∑j∈range (N+29),g i k j:=by
   apply sum_congr rfl;intro i hi;apply sum_congr rfl;intro k hk
   have mem:i+k∈range (N+29):=by simp only[mem_range] at hi hk ⊢;omega
   symm;unfold g
   rw[sum_eq_single (i+k) (fun b _ hb=>if_neg (Ne.symm hb)) (fun hbad=>(hbad mem).elim),if_pos rfl]
  _ = ∑j∈range (N+29),∑k∈range 30,∑i∈range N,g i k j:=flip_three .. 
  _=_:=by
   apply sum_congr rfl;intro j _
   unfold g;simp only[recover]
   have W:(wInt N j:ℝ)=∑k∈range 30,if k≤j ∧ j-k<N then (nums[k]!:ℝ) else 0:=by
    rw[wInt,mixed_sum];push_cast;rfl
   rw[W,Finset.sum_mul];apply sum_congr rfl;intro k _;split <;> simp

def interp (l r:Fin 15→ℝ)(x:ℝ):ℝ:=
 ∑i:Fin 15,(lhs x i.val*l i+rhs x i.val*r i)
theorem integral_interp (l r:Fin 15→ℝ):
 (∫ x in (0:ℝ)..1,interp l r x)=
 ∑i:Fin 15,((wl i:ℝ)*l i+(wr i:ℝ)*r i):=by
 have cl (i:Fin 15):Continuous (fun x=>lhs x i.val):=by unfold lhs sideProd;fun_prop
 have cr (i:Fin 15):Continuous (fun x=>rhs x i.val):=by unfold rhs sideProd;fun_prop
 unfold interp
 rw[intervalIntegral.integral_finsetSum (f:=fun (i:Fin 15)(x:ℝ)=>lhs x i.val*l i+rhs x i.val*r i)
   (fun i _=>((cl i).mul continuous_const|>.add ((cr i).mul continuous_const)).intervalIntegrable _ _)]
 apply sum_congr rfl;intro i _
 rw[intervalIntegral.integral_add (f:=fun x=>lhs x i.val*l i) (g:=fun x=>rhs x i.val*r i) (((cl i).mul continuous_const).intervalIntegrable _ _)
    (((cr i).mul continuous_const).intervalIntegrable _ _),intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const,integral_lhs,integral_rhs]

#print axioms fuse
#print axioms integral_interp
end
end A344388.InnerMoment
