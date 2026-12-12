import FXInnerMoment
open Finset Polynomial
namespace A344388.InnerMoment
noncomputable section
def qC (f:ℝ→ℂ):ℂ:=∑r:Fin 15,(((wl r:ℝ):ℂ)*f (-(r.val:ℝ))+((wr r:ℝ):ℂ)*f ((r.val:ℝ)+1))
theorem momentC (d:ℕ)(hd:d<30):
 (∑ r:Fin 15,(((wl r:ℝ):ℂ)*((-(r.val:ℝ):ℝ):ℂ)^d+((wr r:ℝ):ℂ)*(((r.val:ℝ)+1:ℝ):ℂ)^d))
   =(1/((d:ℝ)+1):ℝ):=by
 have h:=congrArg (fun x:ℝ=>(x:ℂ)) (moment d hd)
 simpa only [Complex.ofReal_sum,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow] using h

theorem qC_sum {ι:Type*}(t:Finset ι)(f:ι→ℝ→ℂ):
 qC (fun x=>∑i∈t,f i x)=∑i∈t,qC (f i):=by
 unfold qC
 simp only [Finset.mul_sum,←Finset.sum_add_distrib];rw[Finset.sum_comm]

theorem qC_term (d:ℕ)(hd:d<30)(c:ℂ):
 qC (fun x=>c*(x:ℂ)^d)=c*((1/((d:ℝ)+1):ℝ):ℂ):=by
 unfold qC
 rw[←momentC d hd,Finset.mul_sum]
 apply Finset.sum_congr rfl;intros;ring

theorem complex_exact (P:ℂ[X])(hp:P.natDegree<30):
 (∫ x in (0:ℝ)..1, P.eval (x:ℂ))=qC (fun x:ℝ=>P.eval (x:ℂ)):=by
 have he:(fun x:ℝ=>P.eval (x:ℂ))=fun x:ℝ=>∑d∈range 30,P.coeff d*(x:ℂ)^d:=
  funext (fun x=>Polynomial.eval_eq_sum_range' hp (x:ℂ))
 change (∫ x in (0:ℝ)..1, (fun y:ℝ=>P.eval (y:ℂ)) x)=qC (fun x:ℝ=>P.eval (x:ℂ))
 rw [he,qC_sum,intervalIntegral.integral_finsetSum (f:=fun (i:ℕ)(x:ℝ)=>P.coeff i*(x:ℂ)^i)
      (fun i _ => (continuous_const.mul (Complex.continuous_ofReal.pow i)).intervalIntegrable _ _)]
 apply Finset.sum_congr rfl;intro d hd
 rw [qC_term d (mem_range.mp hd),intervalIntegral.integral_const_mul]
 congr 1
 simp only [←Complex.ofReal_pow,intervalIntegral.integral_ofReal,integral_pow,one_pow,
            zero_pow (Nat.succ_ne_zero d),sub_zero]
 <;> simp

theorem affine_complex_exact (P:ℂ[X])(hp:P.natDegree<30)(c h:ℂ):
 (∫ x in (0:ℝ)..1,P.eval (c+h*(x:ℂ)))=qC (fun x=>P.eval (c+h*(x:ℂ))):=by
 let Q:ℂ[X]:=C c + C h*X
 have hq:Q.natDegree≤1:=by
  apply (Polynomial.natDegree_add_le ..).trans
  apply max_le
  · rw[Polynomial.natDegree_C];decide
  · exact (Polynomial.natDegree_C_mul_le ..).trans Polynomial.natDegree_X_le
 have hP:(P.comp Q).natDegree<30:=(Polynomial.natDegree_comp_le.trans
  ((Nat.mul_le_mul_left P.natDegree hq).trans_eq (Nat.mul_one _))).trans_lt hp
 simpa [Q,Polynomial.eval_comp] using complex_exact (P.comp Q) hP
#print axioms complex_exact
#print axioms affine_complex_exact
end
end A344388.InnerMoment
