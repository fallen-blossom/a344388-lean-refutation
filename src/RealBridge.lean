import OuterMeshWithWeight
import Analytic818
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open MeasureTheory Set Complex
open scoped Interval Topology
namespace LowContour
open A344388.High

theorem cl_real (x : ℝ) (cs : List ℤ) :
    cRun (x:ℂ) (calcCoeffs cs) =
      ⟨((cl x cs).1 : ℂ), ((cl x cs).2 : ℂ)⟩ := by
  induction cs with
  | nil => simp [cRun,calcCoeffs,cl]
  | cons k ks ih =>
    change cRun (x:ℂ) (((k:ℂ)/((10^16:ℕ):ℂ)) :: calcCoeffs ks) = _
    simp only [cRun,cl,ih]
    push_cast
    norm_num

theorem complexWitness_ofReal (t : ℝ) :
    complexWitness (t:ℂ)=(hr t:ℂ) := by
  have hl : kernelCoeffs = A344388.High.coeffs := by rfl
  unfold complexWitness cLiftWitness hr poly
  dsimp
  have hx : (4*(t:ℂ)/(Real.pi:ℂ)-1) = ((4*t/Real.pi-1:ℝ):ℂ) := by push_cast; rfl
  rw [hx, cl_real, hl]
  push_cast
  rfl

noncomputable def realFold (s u : ℝ) : ℝ :=
  normG * (Real.exp (-(u-Real.exp s)^2/2) + Real.exp (-(u+Real.exp s)^2/2)) *
    (Real.log ((Real.exp s)^2+u^2)/2+hr (Real.arctan (u/Real.exp s)))

theorem foldedTerm_ofReal (s u : ℝ) :
  (cfNorm:ℂ)*foldedKernel (s:ℂ) u*foldedAmplitude complexWitness (s:ℂ) u =
  (realFold s u:ℂ) := by
  unfold foldedKernel foldedAmplitude realFold cfNorm normG
  push_cast
  simp only [← Complex.ofReal_exp, ← Complex.ofReal_sub, ← Complex.ofReal_add,
    ← Complex.ofReal_pow, ← Complex.ofReal_div, ← Complex.ofReal_neg]
  have hl : 0 ≤ (Real.exp s)^2+u^2 := by positivity
  rw [← Complex.ofReal_log hl, ← Complex.ofReal_arctan, complexWitness_ofReal]

end LowContour
#print axioms LowContour.complexWitness_ofReal
#print axioms LowContour.foldedTerm_ofReal
namespace LowContour
open A344388.High

theorem realData_eq_fold (s v : ℝ) :
    A344388.Low.realData s normG v = realFold s (Real.exp v)*Real.exp v := by
  have hv : Real.exp (v-s) = Real.exp v/Real.exp s := Real.exp_sub v s
  have hlog : Real.log ((Real.exp s)^2+(Real.exp v)^2)/2 =
      s+Real.log (1+(Real.exp (v-s))^2)/2 := by
    rw [show (Real.exp s)^2+(Real.exp v)^2=(Real.exp s)^2*(1+(Real.exp (v-s))^2) by
      rw [hv]; field_simp [(Real.exp_pos s).ne'] <;> ring]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
    ring
  have hsub : Real.exp (-(Real.exp v-Real.exp s)^2/2) =
    Real.exp (-(Real.exp v)^2/2)*Real.exp (-(Real.exp s)^2/2)*Real.exp (Real.exp (v+s)) := by
    rw [←Real.exp_add, ←Real.exp_add, Real.exp_add v s]
    congr 1
    ring
  have hadd : Real.exp (-(Real.exp v+Real.exp s)^2/2) =
    Real.exp (-(Real.exp v)^2/2)*Real.exp (-(Real.exp s)^2/2)*Real.exp (-Real.exp (v+s)) := by
    rw [←Real.exp_add, ←Real.exp_add, Real.exp_add v s]
    congr 1
    ring
  unfold realFold A344388.Low.realData
  rw [hlog,hsub,hadd,←hv]
  ring

theorem realFold_continuous (s : ℝ) : Continuous (realFold s) := by
  unfold realFold
  have hr0 : Continuous hr := by
    have h : Continuous fun t:ℝ => complexWitness (t:ℂ) :=
      complexWitness_diff.continuous.comp Complex.continuous_ofReal
    have h' := Complex.continuous_re.comp h
    simpa only [Function.comp_def,complexWitness_ofReal,Complex.ofReal_re] using h'
  apply Continuous.mul
  · fun_prop
  · have hlog : Continuous (fun u:ℝ => Real.log ((Real.exp s)^2+u^2)) := by
      apply Continuous.log (by fun_prop)
      intro u
      positivity
    fun_prop

theorem integral_change_to_realData (s l r : ℝ) :
    (∫ u in Real.exp l..Real.exp r, realFold s u) =
      ∫ v in l..r, A344388.Low.realData s normG v := by
  have h := intervalIntegral.integral_comp_mul_deriv (a:=l) (b:=r)
    (f:=Real.exp) (f':=Real.exp) (g:=realFold s)
    (fun v _ => Real.hasDerivAt_exp v) Real.continuous_exp.continuousOn (realFold_continuous s)
  rw [←h]
  apply intervalIntegral.integral_congr
  intro v hv
  exact (realData_eq_fold s v).symm
end LowContour
#print axioms LowContour.integral_change_to_realData

namespace LowContour
open A344388.High

theorem complexResidual_real (s l r B : ℝ) :
    complexResidual complexWitness (Real.exp l) (Real.exp r) (B:ℂ) (s:ℂ) =
      (((∫ v in l..r, A344388.Low.realData s normG v) - Kreal hr (Real.exp s) - B : ℝ):ℂ) := by
  unfold complexResidual
  simp_rw [foldedTerm_ofReal s]
  rw [intervalIntegral.integral_ofReal, integral_change_to_realData]
  unfold Kreal
  have hex : 0 ≤ Real.exp s := (Real.exp_pos s).le
  rw [abs_of_nonneg hex]
  rw [← Complex.ofReal_exp]
  simp only [← Complex.ofReal_one, ← Complex.ofReal_pow, ← Complex.ofReal_add,
    ← Complex.ofReal_div]
  rw [← Complex.ofReal_log (by positivity : 0 ≤ 1+Real.exp s^2)]
  rw [← Complex.ofReal_arctan, complexWitness_ofReal]
  push_cast
  ring

end LowContour
#print axioms LowContour.complexResidual_real
