import RealBridge
import FXInnerLog
import FXExponentialInner
open Complex
set_option maxRecDepth 18000
noncomputable section
namespace A344388.InnerGauss
open A344388.High LowContour
def inner (s:ℝ)(z:ℂ):ℂ:=(normG:ℂ)*Complex.exp z *
 (gaussC (Complex.exp z) (Real.exp s)+gaussC (-(Complex.exp z)) (Real.exp s)) *
 (Complex.log ((Complex.exp z)^2+((Real.exp s):ℂ)^2)/2+
 complexWitness (Complex.arctan (Complex.exp (z-(s:ℂ)))))

lemma cl_both (x:ℂ)(cs:List ℤ):cRun x (calcCoeffs cs)=cl x cs:=by
 induction cs with
 | nil => rfl
 | cons k ks ih =>
  change cRun x (((k:ℂ)/((10^16:ℕ):ℂ)) :: calcCoeffs ks)=_
  simp only[cRun,cl,ih]
  cases cl x ks with | mk a b => norm_num
lemma witness_hc (x:ℂ):complexWitness x=hc x:=by
 have hl:kernelCoeffs= A344388.High.coeffs := by rfl
 unfold complexWitness cLiftWitness hc poly
 dsimp only
 simp only [cl_both,hl]

theorem inner_real (s v:ℝ):inner s (v:ℂ)=(A344388.Low.realData s normG v:ℂ):=by
 rw[realData_eq_fold]
 unfold inner gaussC realFold
 simp only [←Complex.ofReal_exp,←Complex.ofReal_sub,←Complex.ofReal_add,←Complex.ofReal_neg,
   ←Complex.ofReal_pow, ←Complex.ofReal_div]
 rw[←Complex.ofReal_arctan,complexWitness_ofReal]
 have h:0≤(Real.exp v)^2+(Real.exp s)^2:=by positivity
 rw [←Complex.ofReal_log h]
 rw [Real.exp_sub]
 push_cast
 ring_nf
 <;> try ring

theorem inner_diff {s:ℝ}{z:ℂ}(hz:|z.im|<Real.pi/4):DifferentiableAt ℂ (inner s) z:=by
 have sq':0<((Complex.exp z)^2+((Real.exp s):ℂ)^2).re:=by
  rw[Complex.add_re,←Complex.ofReal_pow,Complex.ofReal_re]
  linarith[exp_sq_re_pos_of_abs_im_lt hz,sq_nonneg (Real.exp s)]
 have hl:= (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl sq'))).differentiableAt.comp z
    (show DifferentiableAt ℂ (fun w:ℂ=>(Complex.exp w)^2+((Real.exp s):ℂ)^2) z by fun_prop)
 have hi: |(z-(s:ℂ)).im|<Real.pi/2:=by simp only[Complex.sub_im,Complex.ofReal_im,sub_zero];linarith[Real.pi_pos]
 have ha:= (arcDifferentiable (exp_re_pos_of_abs_im_lt hi)).comp z
  (show DifferentiableAt ℂ (fun w:ℂ=>Complex.exp (w-(s:ℂ))) z by fun_prop)
 have h0:DifferentiableAt ℂ (fun w:ℂ=>(normG:ℂ)*Complex.exp w *
  (gaussC (Complex.exp w) (Real.exp s)+gaussC (-(Complex.exp w)) (Real.exp s))) z:=by
  unfold gaussC;fun_prop
 exact h0.mul ((hl.div_const 2).add (complexWitness_diff.differentiableAt.comp z ha))
#print axioms witness_hc
#print axioms inner_real
#print axioms inner_diff
end A344388.InnerGauss
end
