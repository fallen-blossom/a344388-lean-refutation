import FXFusedPanel
import Mathlib.Algebra.BigOperators.Fin
open Finset
namespace A344388.InnerMoment
open A344388.Cert A344388.Fixed A344388.LagrangeMesh
noncomputable section
lemma paired_indices {α:Type*}[AddCommMonoid α](g:ℕ→α):
 (∑r:Fin 15,(g (14-r.val)+g (15+r.val)))=∑k∈range 30,g k:=by
 rw[Finset.sum_add_distrib,Fin.sum_univ_eq_sum_range (fun i=>g (14-i)) 15,
  Fin.sum_univ_eq_sum_range (fun i=>g (15+i)) 15]
 rw[Finset.sum_range_reflect g 15,←Finset.sum_range_add g 15 15]
theorem raw_local (i:ℕ)(f:ℕ→ℝ):
 (∫ x in (0:ℝ)..1,interp (fun r=>f (i+(14-r.val))) (fun r=>f (i+(15+r.val))) x)=
  (∑k∈range 30,(nums[k]!:ℝ)*f (i+k))/(D:ℝ):=by
 rw[integral_interp,Finset.sum_div]
 convert paired_indices (fun k=>(nums[k]!:ℝ)*f (i+k)/(D:ℝ)) using 1
 apply Finset.sum_congr rfl;intro r _
 unfold wl wr;push_cast;ring
theorem table_is_integral (N:ℕ)(d:ℝ)(f:ℕ→ℝ):
 (∑i∈range N,d*∫ x in (0:ℝ)..1,interp (fun r=>f (i+(14-r.val))) (fun r=>f (i+(15+r.val))) x)=
  ∑j∈range (N+29),(d*(wInt N j:ℝ)/(D:ℝ))*f j:=by
 simp only[raw_local]
 calc
  _=(d/(D:ℝ))*(∑i∈range N,∑k∈range 30,(nums[k]!:ℝ)*f (i+k)):=by
   rw[Finset.mul_sum];apply sum_congr rfl;intros;ring
  _=_:=by rw[fuse,Finset.mul_sum];apply sum_congr rfl;intros;ring
#print axioms table_is_integral
end
end A344388.InnerMoment
