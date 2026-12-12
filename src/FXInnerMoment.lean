import N75Lebesgue
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Rat.BigOperators
open Finset Polynomial
namespace A344388.InnerMoment
open A344388.Cert A344388.LagrangeMesh
noncomputable section
def wl (r:Fin 15):ℚ:=(nums[14-r.val]!:ℚ)/(D:ℚ)
def wr (r:Fin 15):ℚ:=(nums[15+r.val]!:ℚ)/(D:ℚ)
theorem qmoment : ∀d:Fin 30, (∑r:Fin 15,(wl r*(-(r.val:ℚ))^d.val+
 wr r*((r.val:ℚ)+1)^d.val))=1/((d.val:ℚ)+1):=by decide +kernel
theorem moment (d:ℕ)(hd:d<30):
 (∑r:Fin 15,((wl r:ℝ)*(-(r.val:ℝ))^d+(wr r:ℝ)*((r.val:ℝ)+1)^d))=1/((d:ℝ)+1):=by
 have t:=congrArg (fun z:ℚ=>(z:ℝ)) (qmoment ⟨d,hd⟩)
 simpa only [Rat.cast_sum,Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_neg,Rat.cast_natCast,Rat.cast_div,Rat.cast_one] using t

def quad (f:ℝ→ℝ):ℝ:=∑r:Fin 15,((wl r:ℝ)*f (-(r.val:ℝ))+(wr r:ℝ)*f ((r.val:ℝ)+1))
theorem quad_term (d:ℕ)(hd:d<30)(c:ℝ):quad (fun x=>c*x^d)=c/((d:ℝ)+1):=by
 unfold quad
 calc
  _ = ∑r:Fin 15,c*((wl r:ℝ)*(-(r.val:ℝ))^d+(wr r:ℝ)*((r.val:ℝ)+1)^d):=by
   apply Finset.sum_congr rfl;intros;ring
  _=c*((∑r:Fin 15,((wl r:ℝ)*(-(r.val:ℝ))^d+(wr r:ℝ)*((r.val:ℝ)+1)^d))):=by rw[Finset.mul_sum]
  _=c/((d:ℝ)+1):=by rw[moment d hd];ring

theorem quad_sum {ι:Type*}(t:Finset ι)(f:ι→ℝ→ℝ):
 quad (fun x=>∑i∈t,f i x)=∑i∈t,quad (f i):=by
 unfold quad
 simp only[Finset.mul_sum,←Finset.sum_add_distrib]
 rw[Finset.sum_comm]

theorem polynomial_exact (P:ℝ[X])(hp:P.natDegree<30):
 (∫ x in (0:ℝ)..1, P.eval x)=quad P.eval:=by
 have he:(fun x:ℝ=>P.eval x)=fun x=>∑d∈range 30,P.coeff d*x^d:=funext (Polynomial.eval_eq_sum_range' hp)
 change (∫ x in (0:ℝ)..1,(fun y:ℝ=>P.eval y) x)=quad (fun x:ℝ=>P.eval x)
 rw [he,quad_sum,intervalIntegral.integral_finsetSum (f:=fun (i:ℕ) (x:ℝ)=>P.coeff i*x^i) (fun i _ => (continuous_const.mul (continuous_id.pow i)).intervalIntegrable _ _)]
 apply Finset.sum_congr rfl
 intro d hd
 rw [quad_term d (mem_range.mp hd),intervalIntegral.integral_const_mul,integral_pow]
 simp [div_eq_mul_inv]
#print axioms qmoment
#print axioms polynomial_exact
end
end A344388.InnerMoment
