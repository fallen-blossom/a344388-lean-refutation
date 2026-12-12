import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.LinearAlgebra.Lagrange



open MeasureTheory Metric Set Filter Complex
open scoped Interval Topology

namespace LowContour

theorem holomorphic_truncatedIntegral {f : ℂ → ℝ → ℂ} {a b r : ℝ} {z : ℂ}
    (hr : 0 < r)
    (hC : Continuous (fun p : ℝ × ℂ => f p.2 p.1))
    (hH : ∀ u ∈ uIcc a b, DifferentiableOn ℂ (fun x => f x u) (closedBall z (2*r))) :
    DifferentiableAt ℂ (fun x => ∫ u in a..b, f x u) z := by
  have h_cont (x : ℂ) : Continuous (f x) :=
    hC.comp (continuous_id.prodMk continuous_const)
  have hComp : IsCompact (uIcc a b ×ˢ closedBall z (2*r)) :=
    isCompact_uIcc.prod (isCompact_closedBall z (2*r))
  obtain ⟨B, hB⟩ := IsCompact.exists_bound_of_continuousOn hComp hC.continuousOn
  have hinside {x : ℂ} (hx : x ∈ ball z r) :
      closedBall x r ⊆ closedBall z (2*r) := by
    intro y hy
    rw [mem_closedBall] at hy ⊢
    have htri := dist_triangle y x z
    linarith [mem_ball.mp hx]
  have hD (u : ℝ) (hu : u ∈ uIcc a b) (x : ℂ) (hx : x ∈ ball z r) :
      DiffContOnCl ℂ (fun x' => f x' u) (ball x r) :=
    (hH u hu).diffContOnCl_ball (hinside hx)
  have hderMeas : Measurable (fun u => deriv (fun x => f x u) z) := by
    have pp : Continuous (Function.uncurry (fun (u : ℝ) (x : ℂ) => f x u)) := hC
    exact (measurable_deriv_with_param pp).comp (measurable_id.prodMk measurable_const)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F' := fun x u => deriv (fun y => f y u) x)
    (s := ball z r) (bound := fun _ => B/r) (ball_mem_nhds z hr)
    (Eventually.of_forall fun x => (h_cont x).aestronglyMeasurable)
    ((h_cont z).intervalIntegrable _ _) hderMeas.aestronglyMeasurable ?_
    (intervalIntegrable_const) ?_).2.differentiableAt
  · refine Eventually.of_forall fun u hu x hx => ?_
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr (hD u (uIoc_subset_uIcc hu) x hx) ?_
    intro w hw
    exact hB (u,w) ⟨uIoc_subset_uIcc hu, hinside hx (sphere_subset_closedBall hw)⟩
  · refine Eventually.of_forall fun u hu x hx => ?_
    exact ((hD u (uIoc_subset_uIcc hu) x hx).differentiableAt isOpen_ball (mem_ball_self hr)).hasDerivAt

end LowContour


open Complex
open scoped Real

namespace LowContour

noncomputable def arcQuot (w : ℂ) : ℂ := (1 + w*I)/(1 - w*I)

theorem arcDenomNe {w : ℂ} (hw : 0 < w.re) : 1-w*I ≠ 0 := by
  intro h
  have h' := congrArg Complex.im h
  simp [Complex.sub_im, Complex.mul_im] at h'
  linarith

theorem arcQuot_im {w : ℂ} (hw : 0 < w.re) : 0 < (arcQuot w).im := by
  rw [arcQuot, Complex.div_im, ← sub_div]
  have hEq : (1 + w*I : ℂ).im * (1 - w*I).re -
      (1 + w*I).re * (1 - w*I).im = 2*w.re := by
    simp [Complex.add_im, Complex.add_re, Complex.sub_im, Complex.sub_re,
      Complex.mul_im, Complex.mul_re]
    ring
  rw [hEq]
  exact div_pos (mul_pos (by norm_num) hw) (Complex.normSq_pos.mpr (arcDenomNe hw))

theorem arcDifferentiable {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ Complex.arctan w := by
  have hq : DifferentiableAt ℂ arcQuot w := by
    unfold arcQuot
    have hnum : DifferentiableAt ℂ (fun z : ℂ => 1+z*I) w := by fun_prop
    have hden : DifferentiableAt ℂ (fun z : ℂ => 1-z*I) w := by fun_prop
    exact hnum.div hden (arcDenomNe hw)
  have hs : arcQuot w ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (arcQuot_im hw).ne')
  change DifferentiableAt ℂ (fun z => (-I/2) * Complex.log (arcQuot z)) w
  have hconst : DifferentiableAt ℂ (fun _ : ℂ => -I/2) w := by fun_prop
  exact hconst.mul ((Complex.hasDerivAt_log hs).differentiableAt.comp w hq)

theorem arcRe {w : ℂ} :
    (Complex.arctan w).re = (arcQuot w).arg / 2 := by
  unfold Complex.arctan arcQuot
  simp [Complex.mul_re, Complex.div_re, Complex.log_im]
  ring

theorem arcIm {w : ℂ} :
    (Complex.arctan w).im = -(Real.log ‖arcQuot w‖) / 2 := by
  unfold Complex.arctan arcQuot
  simp [Complex.mul_im, Complex.div_re, Complex.div_im, Complex.log_re]
  ring

end LowContour

namespace LowContour

theorem exp_re_pos_of_abs_im_lt {z : ℂ} (h : |z.im| < Real.pi/2) :
    0 < (Complex.exp z).re := by
  rw [Complex.exp_re]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp h))

theorem exp_sq_re_pos_of_abs_im_lt {z : ℂ} (h : |z.im| < Real.pi/4) :
    0 < (Complex.exp z ^ 2).re := by
  rw [← Complex.exp_nat_mul z 2]
  apply exp_re_pos_of_abs_im_lt
  simp [Complex.mul_im, abs_mul]
  linarith

theorem ratio_exp_re_pos {z : ℂ} {u : ℝ} (hz : |z.im| < Real.pi/4) (hu : 0 < u) :
    0 < ((u : ℂ)/Complex.exp z).re := by
  rw [div_eq_mul_inv, ← Complex.exp_neg, Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  refine mul_pos hu (exp_re_pos_of_abs_im_lt ?_)
  simp only [Complex.neg_im, abs_neg]
  linarith [Real.pi_pos]

noncomputable def foldedKernel (z : ℂ) (u : ℝ) : ℂ :=
  Complex.exp (-((u : ℂ)-Complex.exp z)^2/2) +
  Complex.exp (-((u : ℂ)+Complex.exp z)^2/2)

noncomputable def foldedAmplitude (H : ℂ → ℂ) (z : ℂ) (u : ℝ) : ℂ :=
  Complex.log (Complex.exp z ^ 2 + (u : ℂ)^2)/2 +
  H (Complex.arctan ((u : ℂ)/Complex.exp z))

theorem foldedPointwiseHolomorphic {H : ℂ → ℂ} (hH : Differentiable ℂ H)
    {z : ℂ} {u : ℝ} (hu : 0 < u) (hz : |z.im| < Real.pi/4) :
    DifferentiableAt ℂ (fun w => foldedKernel w u * foldedAmplitude H w u) z := by
  have hk : DifferentiableAt ℂ (fun w => foldedKernel w u) z := by
    unfold foldedKernel
    fun_prop
  have hlogarg : DifferentiableAt ℂ (fun w : ℂ => Complex.exp w ^ 2 + (u : ℂ)^2) z := by
    fun_prop
  have hlog : Complex.exp z ^ 2 + (u : ℂ)^2 ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    rw [Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re]
    exact add_pos_of_pos_of_nonneg (exp_sq_re_pos_of_abs_im_lt hz) (sq_nonneg _)
  have hr : DifferentiableAt ℂ (fun w : ℂ => (u : ℂ)/Complex.exp w) z := by
    have hh : DifferentiableAt ℂ (fun _ : ℂ => (u : ℂ)) z := by fun_prop
    exact hh.div Complex.differentiable_exp.differentiableAt (Complex.exp_ne_zero _)
  have harc := (arcDifferentiable (ratio_exp_re_pos hz hu)).comp z hr
  have hHarc := hH.differentiableAt.comp z harc
  have hd : DifferentiableAt ℂ Complex.log (Complex.exp z ^ 2 + (u : ℂ)^2) :=
    (Complex.hasDerivAt_log hlog).differentiableAt
  have hBase : DifferentiableAt ℂ (fun w : ℂ => Complex.log (Complex.exp w ^ 2 + (u : ℂ)^2)) z := by
    simpa only [Function.comp_def] using hd.comp z hlogarg
  refine hk.mul ?_
  unfold foldedAmplitude
  exact (hBase.div_const _).add hHarc

end LowContour


namespace LowContour

noncomputable def clampIm (θ : ℝ) (z : ℂ) : ℂ :=
  (z.re : ℂ) + ((max (-θ) (min θ z.im) : ℝ) : ℂ) * I

theorem continuous_clampIm (θ : ℝ) : Continuous (clampIm θ) :=
  (Complex.continuous_ofReal.comp Complex.continuous_re).add
    ((Complex.continuous_ofReal.comp
      (continuous_const.max (continuous_const.min Complex.continuous_im))).mul continuous_const)

theorem clampIm_abs_le {θ : ℝ} (hθ : 0 ≤ θ) (z : ℂ) :
    |(clampIm θ z).im| ≤ θ := by
  unfold clampIm
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add]
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clampIm_eq {θ : ℝ} {z : ℂ} (h : |z.im| ≤ θ) : clampIm θ z = z := by
  apply Complex.ext
  · simp [clampIm, Complex.add_re, Complex.mul_re]
  · simp [clampIm, Complex.add_im, Complex.mul_im, min_eq_right (abs_le.mp h).2,
      max_eq_right (abs_le.mp h).1]

noncomputable def clampedKernel (H : ℂ → ℂ) (a θ : ℝ) : ℂ → ℝ → ℂ :=
  fun z u => foldedKernel (clampIm θ z) (max a u) *
    foldedAmplitude H (clampIm θ z) (max a u)

theorem continuous_clampedKernel {H : ℂ → ℂ} (hH : Continuous H) {a θ : ℝ}
    (ha : 0 < a) (hθ : 0 ≤ θ) (hθ' : θ < Real.pi/4) :
    Continuous (fun p : ℝ × ℂ => clampedKernel H a θ p.2 p.1) := by
  let Z : (ℝ × ℂ) → ℂ := fun p => clampIm θ p.2
  let U : (ℝ × ℂ) → ℝ := fun p => max a p.1
  have hZ : Continuous Z := (continuous_clampIm θ).comp continuous_snd
  have hU : Continuous U := continuous_const.max continuous_fst
  have hc : Continuous (fun p => (U p : ℂ)) := Complex.continuous_ofReal.comp hU
  have he : Continuous (fun p => Complex.exp (Z p)) := Complex.continuous_exp.comp hZ
  have hQ : Continuous (fun p => (U p : ℂ)/Complex.exp (Z p)) :=
    hc.div he (fun p => Complex.exp_ne_zero _)
  have harg : Continuous (fun p => Complex.exp (Z p)^2 + (U p : ℂ)^2) :=
    (he.pow 2).add (hc.pow 2)
  have hargLog : Continuous (fun p => Complex.log (Complex.exp (Z p)^2 + (U p : ℂ)^2)) := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    have hsl : Complex.exp (Z p)^2 + (U p : ℂ)^2 ∈ Complex.slitPlane := by
      apply Complex.mem_slitPlane_iff.mpr
      left
      rw [Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re]
      have hz := (clampIm_abs_le hθ p.2).trans_lt hθ'
      exact add_pos_of_pos_of_nonneg (exp_sq_re_pos_of_abs_im_lt hz) (sq_nonneg _)
    have hcLog : ContinuousAt Complex.log (Complex.exp (Z p)^2 + (U p : ℂ)^2) :=
      (Complex.hasDerivAt_log hsl).continuousAt
    exact ContinuousAt.comp' (f := fun q : ℝ × ℂ => Complex.exp (Z q)^2 + (U q : ℂ)^2)
      (x := p) hcLog harg.continuousAt
  have hArc : Continuous (fun p => Complex.arctan ((U p:ℂ)/Complex.exp (Z p))) := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    have hz := (clampIm_abs_le hθ p.2).trans_lt hθ'
    have hu : 0 < U p := ha.trans_le (le_max_left _ _)
    have hcArc : ContinuousAt Complex.arctan ((U p : ℂ)/Complex.exp (Z p)) :=
      (arcDifferentiable (ratio_exp_re_pos hz hu)).continuousAt
    exact ContinuousAt.comp' (f := fun q : ℝ × ℂ => (U q : ℂ)/Complex.exp (Z q))
      (x := p) hcArc hQ.continuousAt
  have hK : Continuous (fun p => foldedKernel (Z p) (U p)) := by
    unfold foldedKernel
    fun_prop
  exact hK.mul ((hargLog.div_const _).add (hH.comp hArc))

end LowContour


namespace LowContour

theorem actualFoldedIntegralHolomorphic {H : ℂ → ℂ} (hH : Differentiable ℂ H)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {z : ℂ} (hz : |z.im| < Real.pi/4) :
    DifferentiableAt ℂ (fun w => ∫ u in a..b, foldedKernel w u * foldedAmplitude H w u) z := by
  let θ := (|z.im| + Real.pi/4)/2
  let r := (θ - |z.im|)/4
  have hθi : |z.im| < θ := by dsimp [θ]; linarith
  have hθp : 0 ≤ θ := (abs_nonneg _).trans hθi.le
  have hθ : θ < Real.pi/4 := by dsimp [θ]; linarith
  have hr : 0 < r := by dsimp [r]; linarith
  have hreach (w : ℂ) (hw : w ∈ closedBall z (2*r)) : |w.im| ≤ θ := by
    have he : (w-z).im = w.im-z.im := Complex.sub_im _ _
    have hn := Complex.abs_im_le_norm (w-z)
    rw [he, ← dist_eq_norm] at hn
    have h1 := (abs_sub_abs_le_abs_sub w.im z.im)
    have h2 := mem_closedBall.mp hw
    dsimp [r] at h2
    linarith
  have hEq (u : ℝ) (hu : u ∈ uIcc a b) (w : ℂ) (hw : w ∈ closedBall z (2*r)) :
      clampedKernel H a θ w u = foldedKernel w u * foldedAmplitude H w u := by
    have hge : a ≤ u := (show u ∈ Icc a b by simpa only [uIcc_of_le hab] using hu).1
    simp only [clampedKernel, clampIm_eq (hreach _ hw), max_eq_right hge]
  have hJoint := continuous_clampedKernel hH.continuous ha hθp hθ
  have hPoint : ∀ u ∈ uIcc a b,
      DifferentiableOn ℂ (fun w => clampedKernel H a θ w u) (closedBall z (2*r)) := by
    intro u hu
    have hge : a ≤ u := (show u ∈ Icc a b by simpa only [uIcc_of_le hab] using hu).1
    have hD : DifferentiableOn ℂ (fun w => foldedKernel w u * foldedAmplitude H w u)
        (closedBall z (2*r)) := fun w hw => (foldedPointwiseHolomorphic hH (ha.trans_le hge)
      ((hreach _ hw).trans_lt hθ)).differentiableWithinAt
    exact hD.congr (hEq u hu)
  have hd := holomorphic_truncatedIntegral hr hJoint hPoint
  apply hd.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds z (show 0 < 2*r by positivity)] with w hw
  exact intervalIntegral.integral_congr fun u hu => (hEq u hu w (ball_subset_closedBall hw)).symm

end LowContour


namespace LowContour

theorem arcRe_mem {w : ℂ} (hw : 0 < w.re) :
    0 ≤ (Complex.arctan w).re ∧ (Complex.arctan w).re ≤ Real.pi/2 := by
  rw [arcRe]
  exact ⟨div_nonneg (Complex.arg_nonneg_iff.mpr (arcQuot_im hw).le) (by norm_num),
    div_le_div_of_nonneg_right (Complex.arg_le_pi _) (by norm_num)⟩

theorem arcSq_mem {w : ℂ} {δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ < 1)
    (hw : |w.im| ≤ δ*‖w‖) :
    (1-δ)/(1+δ) ≤ ‖arcQuot w‖^2 ∧ ‖arcQuot w‖^2 ≤ (1+δ)/(1-δ) := by
  let A : ℝ := 1+‖w‖^2
  have hA : 0 < A := by dsimp [A]; positivity
  have hAbs : 2*|w.im| ≤ δ*A := by
    have hN : 2*‖w‖ ≤ A := by dsimp [A]; nlinarith [sq_nonneg (‖w‖-1)]
    calc
      2*|w.im| ≤ 2*(δ*‖w‖) := mul_le_mul_of_nonneg_left hw (by norm_num)
      _ = δ*(2*‖w‖) := by ring
      _ ≤ δ*A := mul_le_mul_of_nonneg_left hN hδ
  have hrN : normSq (1+w*I) = A - 2*w.im := by
    unfold A
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    ring
  have hrD : normSq (1-w*I) = A + 2*w.im := by
    unfold A
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
    ring
  have hl := (abs_le.mp (show |2*w.im| ≤ δ*A by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ (2:ℝ) by norm_num)]
    exact hAbs)).1
  have hu := (abs_le.mp (show |2*w.im| ≤ δ*A by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ (2:ℝ) by norm_num)]
    exact hAbs)).2
  rw [Complex.sq_norm, arcQuot, Complex.normSq_div, hrN, hrD]
  have hlo : 0 < (1-δ)*A := mul_pos (sub_pos.mpr h1) hA
  have hhi : 0 < (1+δ)*A := mul_pos (by linarith) hA
  constructor
  · calc
      (1-δ)/(1+δ) = ((1-δ)*A)/((1+δ)*A) := by field_simp
      _ ≤ (A-2*w.im)/(A+2*w.im) := by
        exact div_le_div₀ (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
  · calc
      (A-2*w.im)/(A+2*w.im) ≤ ((1+δ)*A)/((1-δ)*A) := by
        exact div_le_div₀ hhi.le (by nlinarith) hlo (by nlinarith)
      _ = (1+δ)/(1-δ) := by field_simp

theorem arcIm_bound {w : ℂ} {δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ < 1)
    (hw : |w.im| ≤ δ*‖w‖) :
    |(Complex.arctan w).im| ≤ Real.log ((1+δ)/(1-δ))/4 := by
  let V : ℝ := (1+δ)/(1-δ)
  have hV : 0 < V := div_pos (by linarith) (sub_pos.mpr h1)
  have hi : (1-δ)/(1+δ) = V⁻¹ := by simp [V, inv_div]
  have hs := arcSq_mem hδ h1 hw
  have hS : 0 < ‖arcQuot w‖^2 := (div_pos (sub_pos.mpr h1) (by linarith)).trans_le hs.1
  have hl := Real.log_le_log (inv_pos.mpr hV) (hi ▸ hs.1)
  have hu := Real.log_le_log hS hs.2
  rw [Real.log_pow, Real.log_inv] at hl
  norm_num at hl
  rw [Real.log_pow] at hu
  rw [arcIm]
  change |-(Real.log ‖arcQuot w‖) / 2| ≤ Real.log V / 4
  change (2:ℝ) * Real.log ‖arcQuot w‖ ≤ Real.log V at hu
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end LowContour


namespace LowContour

theorem arcAffineNormBound {w : ℂ} {B C : ℝ} (hw : 0 < w.re)
    (hB : |(Complex.arctan w).im| ≤ B) (hC : 0 ≤ C)
    (hCB : 1+(4*B/Real.pi)^2 ≤ C^2) :
    ‖4*Complex.arctan w/(Real.pi : ℂ)-1‖ ≤ C := by
  let ψ := Complex.arctan w
  let t : ℂ := 4*ψ/(Real.pi : ℂ)-1
  have hRe : t.re = 4*ψ.re/Real.pi-1 := by
    dsimp [t]; simp [Complex.sub_re, Complex.mul_re]
  have hIm : t.im = 4*ψ.im/Real.pi := by
    dsimp [t]; simp [Complex.sub_im, Complex.mul_im]
  have hReb : |t.re| ≤ 1 := by
    have h0 := (arcRe_mem hw).1
    have h2 := (arcRe_mem hw).2
    rw [hRe]
    apply abs_le.mpr
    constructor
    · have : 0 ≤ 4*ψ.re/Real.pi := by dsimp [ψ]; positivity
      linarith
    · have h : 4*ψ.re/Real.pi ≤ 2 :=
        (div_le_iff₀ Real.pi_pos).2 (by dsimp [ψ]; linarith)
      linarith
  have hImb : |t.im| ≤ 4*B/Real.pi := by
    rw [hIm, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (show (0:ℝ)<4 by norm_num)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hB (by norm_num)) Real.pi_pos.le
  have hT : ‖t‖^2 = t.re^2+t.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  change ‖t‖ ≤ C
  apply (sq_le_sq₀ (norm_nonneg _) hC).mp
  rw [hT]
  refine (add_le_add ?_ ?_).trans hCB
  · simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hReb (2:ℕ)
  · simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hImb (2:ℕ)

end LowContour


open Finset

namespace LowContour

theorem expSector {z : ℂ} {δ : ℝ} (hz : |z.im| ≤ δ) :
    |(Complex.exp z).im| ≤ δ*‖Complex.exp z‖ := by
  rw [Complex.exp_im, Complex.norm_exp, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm δ]
  exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs.trans hz) (Real.exp_pos _).le

theorem ratioSector {z : ℂ} {u δ : ℝ} (hu : 0 ≤ u) (hz : |z.im| ≤ δ) :
    |((u : ℂ)/Complex.exp z).im| ≤ δ*‖(u : ℂ)/Complex.exp z‖ := by
  rw [div_eq_mul_inv, ← Complex.exp_neg, Complex.mul_im, Complex.ofReal_im,
    Complex.ofReal_re, zero_mul, add_zero, Complex.norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg hu]
  have h' : |(-z).im| ≤ δ := by simpa only [Complex.neg_im, abs_neg] using hz
  calc
    u*|(Complex.exp (-z)).im| ≤ u*(δ*‖Complex.exp (-z)‖) :=
      mul_le_mul_of_nonneg_left (expSector h') hu
    _ = δ*(u*‖Complex.exp (-z)‖) := by ring

theorem arc_coarse (w : ℂ) (hw : 0 < w.re)
    (h : |w.im| ≤ (7/10 : ℝ)*‖w‖) : ‖4*Complex.arctan w/(Real.pi : ℂ)-1‖ ≤ 6/5 := by
  have he := Real.sum_le_exp_of_nonneg (x := (19/10 : ℝ)) (by norm_num) 4
  have hl : Real.log (17/3 : ℝ) ≤ 19/10 :=
    (Real.log_le_iff_le_exp (by norm_num)).2
      ((show (17/3 : ℝ) ≤ ∑ i ∈ Finset.range 4, (19/10 : ℝ)^i/(Nat.factorial i : ℝ) by
         norm_num [Finset.sum_range_succ, Nat.factorial]).trans he)
  have hi := arcIm_bound (δ := (7/10 : ℝ)) (by norm_num) (by norm_num) h
  norm_num at hi
  have hI : |(Complex.arctan w).im| ≤ 19/40 := by linarith
  apply arcAffineNormBound hw hI (by norm_num)
  have hd : 4*(19/40 : ℝ)/Real.pi ≤ 19/30 :=
    (div_le_iff₀ Real.pi_pos).2 (by nlinarith [Real.pi_gt_three])
  have hf := pow_le_pow_left₀ (show 0 ≤ 4*(19/40 : ℝ)/Real.pi by positivity) hd (2:ℕ)
  linarith

theorem arc_fine (w : ℂ) (hw : 0 < w.re)
    (h : |w.im| ≤ (1/5 : ℝ)*‖w‖) : ‖4*Complex.arctan w/(Real.pi : ℂ)-1‖ ≤ 21/20 := by
  have he := Real.sum_le_exp_of_nonneg (x := (1/2 : ℝ)) (by norm_num) 3
  have hl : Real.log (3/2 : ℝ) ≤ 1/2 :=
    (Real.log_le_iff_le_exp (by norm_num)).2
      ((show (3/2 : ℝ) ≤ ∑ i ∈ Finset.range 3, (1/2 : ℝ)^i/(Nat.factorial i : ℝ) by
         norm_num [Finset.sum_range_succ, Nat.factorial]).trans he)
  have hi := arcIm_bound (δ := (1/5 : ℝ)) (by norm_num) (by norm_num) h
  norm_num at hi
  have hI : |(Complex.arctan w).im| ≤ 1/8 := by linarith
  apply arcAffineNormBound hw hI (by norm_num)
  have hd : 4*(1/8 : ℝ)/Real.pi ≤ 1/6 :=
    (div_le_iff₀ Real.pi_pos).2 (by nlinarith [Real.pi_gt_three])
  have hf := pow_le_pow_left₀ (show 0 ≤ 4*(1/8 : ℝ)/Real.pi by positivity) hd (2:ℕ)
  linarith

end LowContour



open Complex

namespace LowContour

noncomputable def cRun (z : ℂ) : List ℂ → ℂ × ℂ
  | [] => (0, 0)
  | c :: cs =>
    let t := cRun z cs
    (c + 2*z*t.1 - t.2, t.1)

noncomputable def cWeight (r : ℝ) : List ℂ → ℝ
  | [] => 0
  | c :: cs => ‖c‖ + r*cWeight r cs

theorem nonneg_cWeight {r : ℝ} (hr : 0 ≤ r) (cs : List ℂ) : 0 ≤ cWeight r cs := by
  induction cs with
  | nil => exact le_rfl
  | cons c cs ih => exact add_nonneg (norm_nonneg _) (mul_nonneg hr ih)

theorem cRun_bound {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hstep : 2*‖z‖ + 1/r ≤ r) (cs : List ℂ) :
    ‖(cRun z cs).1‖ ≤ cWeight r cs ∧
      ‖(cRun z cs).2‖ ≤ cWeight r cs/r := by
  induction cs with
  | nil => simp [cRun, cWeight]
  | cons c cs ih =>
    let t := cRun z cs
    let W := cWeight r cs
    have hW : 0 ≤ W := nonneg_cWeight hr.le cs
    have hA : ‖t.1‖ ≤ W := ih.1
    have hB : ‖t.2‖ ≤ W/r := ih.2
    change ‖c+2*z*t.1-t.2‖ ≤ ‖c‖+r*W ∧ ‖t.1‖ ≤ (‖c‖+r*W)/r
    constructor
    · calc
        ‖c+2*z*t.1-t.2‖ ≤ ‖c+2*z*t.1‖+‖t.2‖ := norm_sub_le _ _
        _ ≤ (‖c‖+(2*‖z‖)*W)+W/r := by
          have hmul : ‖2*z*t.1‖ ≤ (2*‖z‖)*W := by
            have htwo : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
            rw [norm_mul, norm_mul, htwo]
            exact mul_le_mul_of_nonneg_left hA (by positivity)
          exact add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl hmul)) hB
        _ = ‖c‖+(2*‖z‖+1/r)*W := by ring
        _ ≤ ‖c‖+r*W := add_le_add le_rfl (mul_le_mul_of_nonneg_right hstep hW)
    · refine hA.trans ((le_div_iff₀ hr).2 ?_)
      rw [mul_comm]
      exact le_add_of_nonneg_left (norm_nonneg _)

theorem cPoly_bound {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hstep : 2*‖z‖ + 1/r ≤ r) (cs : List ℂ) :
    ‖z*(cRun z cs).1-(cRun z cs).2‖ ≤ r*cWeight r cs := by
  have hA := (cRun_bound hr hstep cs).1
  have hB := (cRun_bound hr hstep cs).2
  calc
    ‖z*(cRun z cs).1-(cRun z cs).2‖ ≤
        ‖z*(cRun z cs).1‖+‖(cRun z cs).2‖ := norm_sub_le _ _
    _ ≤ ‖z‖*cWeight r cs+cWeight r cs/r := by
      rw [norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hA (norm_nonneg _)) hB
    _ = (‖z‖+1/r)*cWeight r cs := by ring
    _ ≤ r*cWeight r cs := mul_le_mul_of_nonneg_right (by linarith [norm_nonneg z])
      (nonneg_cWeight hr.le cs)

end LowContour

namespace LowContour

theorem cRun_differentiable (cs : List ℂ) :
    Differentiable ℂ (fun z => (cRun z cs).1) ∧
      Differentiable ℂ (fun z => (cRun z cs).2) := by
  induction cs with
  | nil =>
    constructor <;> change Differentiable ℂ (fun _ : ℂ => (0 : ℂ)) <;> fun_prop
  | cons c cs ih =>
    constructor
    · change Differentiable ℂ
        (fun z => c + 2*z*(cRun z cs).1-(cRun z cs).2)
      have A := ih.1
      have B := ih.2
      fun_prop
    · exact ih.1

noncomputable def cLiftWitness (cs : List ℂ) (κ θ : ℂ) : ℂ :=
  let x := 4*θ/κ-1
  x*(cRun x cs).1-(cRun x cs).2

theorem cLiftWitness_differentiable (cs : List ℂ) (κ : ℂ) : Differentiable ℂ (cLiftWitness cs κ) := by
  have hA := (cRun_differentiable cs).1
  have hB := (cRun_differentiable cs).2
  have hx : Differentiable ℂ (fun θ : ℂ => 4*θ/κ-1) := by fun_prop
  unfold cLiftWitness
  exact (hx.mul (hA.comp hx)).sub (hB.comp hx)

end LowContour


namespace LowContour

def ratWeight (r : ℚ) : List ℤ → ℚ
  | [] => 0
  | c :: cs => (c.natAbs : ℚ) / ((10^16 : ℕ) : ℚ) + r*ratWeight r cs

noncomputable def calcCoeffs (cs : List ℤ) : List ℂ :=
  cs.map (fun c => (c : ℂ)/((10^16 : ℕ) : ℂ))

theorem cast_ratWeight (r : ℚ) (cs : List ℤ) :
    cWeight (r : ℝ) (calcCoeffs cs) = (ratWeight r cs : ℝ) := by
  induction cs with
  | nil => simp [cWeight, calcCoeffs, ratWeight]
  | cons c cs ih =>
    have hc : ‖(c : ℂ)/((10^16 : ℕ) : ℂ)‖ =
        (c.natAbs : ℝ) / ((10^16 : ℕ) : ℝ) := by
      rw [norm_div, Complex.norm_natCast]
      simp [Complex.norm_intCast]
    change ‖(c : ℂ)/((10^16 : ℕ) : ℂ)‖ + (r : ℝ)*cWeight (r : ℝ) (calcCoeffs cs) = _
    rw [hc, ih, ratWeight, Rat.cast_add, Rat.cast_mul, Rat.cast_div,
      Rat.cast_natCast, Rat.cast_natCast]


def kernelCoeffs : List ℤ := [3635410559798733,-282833330806564,-167543412442011,-72288829778350,-18925211664751,9829739542600,7879530184060,1659949088061,-1348413499549,-1321520227944,-391429108873,200853298927,283709618011,128782815275,-15699059792,-64680370667,-44805320969,-8702521822,12425354877,14477568414,6890859521,-622203938,-3805983158,-3168404415,-1096151716,527498999,1036718266,738247222,187749583,-185653370,-284908167,-187739416,-35072912,43794435,108080656,48897420]

theorem ratWeight_coarse :
    (14/5 : ℚ)*ratWeight (14/5) kernelCoeffs ≤ 125553692 := by decide +kernel

theorem ratWeight_fine :
    (5/2 : ℚ)*ratWeight (5/2) kernelCoeffs ≤ 2353258 := by decide +kernel

theorem cKernel_coarse (z : ℂ) (hz : ‖z‖ ≤ (6/5 : ℝ)) :
    ‖z*(cRun z (calcCoeffs kernelCoeffs)).1-(cRun z (calcCoeffs kernelCoeffs)).2‖
      ≤ 125553692 := by
  have h := cPoly_bound (z := z) (r := (14/5 : ℝ)) (by norm_num) (by linarith)
    (calcCoeffs kernelCoeffs)
  have hR := cast_ratWeight (14/5) kernelCoeffs
  push_cast at hR
  rw [hR] at h
  refine h.trans ?_
  have ht : (↑((14/5 : ℚ) * ratWeight (14/5) kernelCoeffs) : ℝ) ≤ 125553692 := by
    exact_mod_cast ratWeight_coarse
  push_cast at ht
  exact ht

theorem cKernel_fine (z : ℂ) (hz : ‖z‖ ≤ (21/20 : ℝ)) :
    ‖z*(cRun z (calcCoeffs kernelCoeffs)).1-(cRun z (calcCoeffs kernelCoeffs)).2‖
      ≤ 2353258 := by
  have h := cPoly_bound (z := z) (r := (5/2 : ℝ)) (by norm_num) (by linarith)
    (calcCoeffs kernelCoeffs)
  have hR := cast_ratWeight (5/2) kernelCoeffs
  push_cast at hR
  rw [hR] at h
  refine h.trans ?_
  have ht : (↑((5/2 : ℚ) * ratWeight (5/2) kernelCoeffs) : ℝ) ≤ 2353258 := by
    exact_mod_cast ratWeight_fine
  push_cast at ht
  exact ht

end LowContour



open Complex

namespace LowContour

noncomputable def gaussC (r : ℂ) (u : ℝ) : ℂ :=
  Complex.exp (-((u : ℂ)-r)^2/2)

theorem gaussC_norm (r : ℂ) (u : ℝ) :
    ‖gaussC r u‖ = Real.exp (r.im^2/2) * Real.exp (-(u-r.re)^2/2) := by
  unfold gaussC
  rw [Complex.norm_exp, ← Real.exp_add]
  congr 1
  rw [show (2:ℂ) = (2:ℝ) by norm_num, Complex.div_ofReal_re, Complex.neg_re,
    pow_two, Complex.mul_re]
  simp [Complex.sub_re, Complex.sub_im]
  ring

theorem gaussFold_norm_le (r : ℂ) (u : ℝ) :
    ‖gaussC r u + gaussC (-r) u‖ ≤ Real.exp (r.im^2/2) *
      (Real.exp (-(u-r.re)^2/2)+Real.exp (-(u+r.re)^2/2)) := by
  refine (norm_add_le _ _).trans_eq ?_
  rw [gaussC_norm, gaussC_norm, Complex.neg_re, Complex.neg_im, neg_sq, sub_neg_eq_add, mul_add]

end LowContour


open MeasureTheory ProbabilityTheory Set

namespace LowContour

noncomputable def cfNorm : ℝ := 1/Real.sqrt (2*Real.pi)

theorem gaussianPdf_trunc_le_one {a b : ℝ} (hab : a ≤ b) (r : ℝ) :
    (∫ u in a..b, gaussianPDFReal r 1 u) ≤ 1 := by
  rw [intervalIntegral.integral_of_le hab]
  exact (setIntegral_le_integral (integrable_gaussianPDFReal _ _)
    (Filter.Eventually.of_forall (gaussianPDFReal_nonneg _ _))).trans_eq
      (integral_gaussianPDFReal_eq_one _ one_ne_zero)

theorem folded_integral_norm_le {a b D : ℝ} (hab : a ≤ b) (hD : 0 ≤ D) (r : ℂ)
    (A : ℝ → ℂ)
    (hA : ∀ u ∈ Icc a b, ‖A u‖ ≤ D)
    (hi : IntervalIntegrable (fun u => (cfNorm : ℂ) *
      (gaussC r u + gaussC (-r) u) * A u) volume a b) :
    ‖∫ u in a..b, (cfNorm : ℂ) * (gaussC r u + gaussC (-r) u) * A u‖ ≤
      (Real.exp (r.im^2/2)*D)*2 := by
  let M := Real.exp (r.im^2/2)*D
  have hm : 0 ≤ M := mul_nonneg (Real.exp_pos _).le hD
  let p : ℝ → ℝ := fun u => gaussianPDFReal r.re 1 u + gaussianPDFReal (-r.re) 1 u
  have hp : IntervalIntegrable p volume a b := ((integrable_gaussianPDFReal _ _).add
    (integrable_gaussianPDFReal _ _)).intervalIntegrable
  have hcf : 0 ≤ cfNorm := by unfold cfNorm; positivity
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
  calc
    (∫ u in a..b, ‖(cfNorm:ℂ)*(gaussC r u+gaussC (-r) u)*A u‖) ≤
        ∫ u in a..b, M*p u := by
      apply intervalIntegral.integral_mono_on hab hi.norm (hp.const_mul M)
      intro u hu
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcf]
      have h := mul_le_mul_of_nonneg_left (gaussFold_norm_le r u) hcf
      calc
        cfNorm * ‖gaussC r u+gaussC (-r) u‖ * ‖A u‖ ≤
          cfNorm * (Real.exp (r.im^2/2) *
            (Real.exp (-(u-r.re)^2/2)+Real.exp (-(u+r.re)^2/2))) * D :=
          mul_le_mul h (hA u hu) (norm_nonneg _) (by positivity)
        _ = M*p u := by
          dsimp [M,p,cfNorm]
          simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_neg_eq_add, one_div]
          ring
    _ = M*(∫ u in a..b, p u) := intervalIntegral.integral_const_mul _ _
    _ ≤ M*2 := by
      refine mul_le_mul_of_nonneg_left ?_ hm
      dsimp [p]
      rw [intervalIntegral.integral_add (integrable_gaussianPDFReal _ _).intervalIntegrable
        (integrable_gaussianPDFReal _ _).intervalIntegrable]
      linarith [gaussianPdf_trunc_le_one hab r.re, gaussianPdf_trunc_le_one hab (-r.re)]

end LowContour



open Complex

namespace LowContour

theorem log_norm_le_74 {v : ℂ} (hLo : Real.exp (-70) ≤ ‖v‖)
    (hHi : ‖v‖ ≤ Real.exp 70) : ‖Complex.log v‖ ≤ 74 := by
  have hp : 0 < ‖v‖ := (Real.exp_pos _).trans_le hLo
  have hL := Real.log_le_log (Real.exp_pos (-70)) hLo
  have hU := Real.log_le_log hp hHi
  rw [Real.log_exp] at hL hU
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.log_re, Complex.log_im]
  exact (add_le_add (abs_le.mpr ⟨hL,hU⟩) ((Complex.abs_arg_le_pi _).trans Real.pi_lt_four.le)).trans_eq
    (by norm_num)

theorem log_square_sum_bound {z : ℂ} {u : ℝ} (hZ : -32 ≤ z.re)
    (hI : |z.im| ≤ 7/10) (hM : ‖Complex.exp z‖ ≤ 21) (hu : |u| ≤ 34) :
    ‖Complex.log (Complex.exp z ^ 2 + (u : ℂ)^2)‖ ≤ 74 := by
  apply log_norm_le_74
  · have hCos : (1/50 : ℝ) ≤ Real.cos (2*z.im) := by
      have hi : |2*z.im| ≤ (7/5:ℝ) := by
        rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]; linarith
      have hs := pow_le_pow_left₀ (abs_nonneg _) hi (2:ℕ)
      rw [sq_abs] at hs
      nlinarith [Real.one_sub_sq_div_two_le_cos (x := 2*z.im)]
    have hReal :
        (Complex.exp z ^ 2 + (u : ℂ)^2).re = Real.exp (2*z.re)*Real.cos (2*z.im) + u^2 := by
      rw [Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re, ← Complex.exp_nat_mul z 2,
        Complex.exp_re]
      norm_num [Complex.mul_re, Complex.mul_im]
    have hge : Real.exp (-64) ≤ Real.exp (2*z.re) :=
      Real.exp_le_exp.mpr (by linarith)
    have h6 : (50 : ℝ) ≤ Real.exp 6 := by
      have hx := Real.sum_le_exp_of_nonneg (x := (6:ℝ)) (by norm_num) 4
      exact (show (50:ℝ) ≤ ∑ i ∈ Finset.range 4, (6:ℝ)^i/(Nat.factorial i : ℝ) by
        norm_num [Finset.sum_range_succ,Nat.factorial]).trans hx
    have hbase : Real.exp (-70) ≤ Real.exp (-64)*(1/50) := by
      rw [show (-64:ℝ) = -70+6 by norm_num, Real.exp_add]
      nlinarith [mul_le_mul_of_nonneg_left h6 (Real.exp_pos (-70)).le]
    calc
      Real.exp (-70) ≤ Real.exp (-64)*(1/50) := hbase
      _ ≤ (Complex.exp z ^ 2 + (u : ℂ)^2).re := by
        rw [hReal]
        have hP := mul_le_mul hge hCos (by norm_num) (Real.exp_pos _).le
        linarith [sq_nonneg u]
      _ ≤ ‖Complex.exp z ^ 2 + (u : ℂ)^2‖ := Complex.re_le_norm _
  · have hexp : (1600:ℝ) ≤ Real.exp 70 := by
      have hx := Real.sum_le_exp_of_nonneg (x := (70:ℝ)) (by norm_num) 3
      exact (show (1600:ℝ) ≤ ∑ i ∈ Finset.range 3, (70:ℝ)^i/(Nat.factorial i : ℝ) by
        norm_num [Finset.sum_range_succ,Nat.factorial]).trans hx
    calc
      ‖Complex.exp z ^ 2 + (u : ℂ)^2‖ ≤ ‖Complex.exp z ^ 2‖ + ‖(u : ℂ)^2‖ := norm_add_le _ _
      _ ≤ 1600 := by
        rw [norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs]
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) hM (2:ℕ),
          pow_le_pow_left₀ (abs_nonneg _) hu (2:ℕ)]
      _ ≤ Real.exp 70 := hexp

end LowContour


open MeasureTheory Metric Set Complex

namespace LowContour

noncomputable def complexResidual (H : ℂ → ℂ) (a b : ℝ) (B z : ℂ) : ℂ :=
  (∫ u in a..b, (cfNorm : ℂ) * foldedKernel z u * foldedAmplitude H z u) -
  Complex.log (1 + Complex.exp z^2)/2 - H (Complex.arctan (Complex.exp z)) - B

theorem foldedKernel_eq (z : ℂ) (u : ℝ) :
    foldedKernel z u = gaussC (Complex.exp z) u + gaussC (-Complex.exp z) u := by
  simp [foldedKernel, gaussC, sub_neg_eq_add]

theorem complexResidualNorm_of_witness {a b δ K E : ℝ} {z B : ℂ} {H : ℂ → ℂ}
    (hab : a ≤ b) (ha : 0 < a) (hb : b ≤ 34)
    (hZ : -32 ≤ z.re) (hI : |z.im| ≤ δ) (hδ : δ ≤ 7/10)
    (hM : ‖Complex.exp z‖ ≤ 21) (hK : 0 ≤ K) (hB : ‖B‖ ≤ 1)
    (hE : Real.exp ((Complex.exp z).im^2/2) ≤ E)
    (hW : ∀ w : ℂ, 0 < w.re → |w.im| ≤ δ*‖w‖ → ‖H (Complex.arctan w)‖ ≤ K)
    (hi : IntervalIntegrable (fun u => (cfNorm : ℂ)*foldedKernel z u*foldedAmplitude H z u)
        volume a b) :
    ‖complexResidual H a b B z‖ ≤ E*(37+K)*2+37+K+1 := by
  have hz : |z.im| < Real.pi/4 := lt_of_le_of_lt (hI.trans hδ) (by linarith [Real.pi_gt_three])
  have hA : ∀ u ∈ Icc a b, ‖foldedAmplitude H z u‖ ≤ 37+K := by
    intro u hu
    have hu0 := ha.trans_le hu.1
    have hLog := log_square_sum_bound hZ (hI.trans hδ) hM
      (show |u| ≤ 34 by rw [abs_of_pos hu0]; exact hu.2.trans hb)
    have hWitness := hW ((u : ℂ)/Complex.exp z)
      (ratio_exp_re_pos hz hu0) (ratioSector hu0.le hI)
    unfold foldedAmplitude
    refine (norm_add_le _ _).trans (add_le_add ?_ hWitness)
    rw [norm_div]
    have hn : ‖(2:ℂ)‖ = (2:ℝ) := by norm_num
    rw [hn]
    linarith
  have hInt := folded_integral_norm_le hab (show 0 ≤ 37+K by linarith)
    (Complex.exp z) (foldedAmplitude H z) hA (by simpa only [foldedKernel_eq] using hi)
  have hInt' : ‖∫ u in a..b, (cfNorm : ℂ)*foldedKernel z u*foldedAmplitude H z u‖
      ≤ E*(37+K)*2 := by
    simp only [foldedKernel_eq]
    exact hInt.trans (by gcongr)
  have hLogCenter0 := log_square_sum_bound (u := 1) hZ (hI.trans hδ) hM (by norm_num)
  have hLogCenter : ‖Complex.log (1+Complex.exp z^2)/2‖ ≤ 37 := by
    rw [norm_div]
    have hn : ‖(2:ℂ)‖ = (2:ℝ) := by norm_num
    rw [hn]
    norm_num at hLogCenter0
    rw [add_comm]
    linarith
  have hCenter := hW (Complex.exp z)
    (exp_re_pos_of_abs_im_lt (hz.trans (by linarith [Real.pi_pos]))) (expSector hI)
  unfold complexResidual
  apply (norm_sub_le _ _).trans
  refine add_le_add ?_ hB
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add hInt' hLogCenter)) hCenter)

end LowContour


namespace LowContour

theorem folded_normalized_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {H : ℂ → ℂ} (hH : Continuous H) {z : ℂ} (hz : |z.im| < Real.pi/4) :
    IntervalIntegrable (fun u => (cfNorm : ℂ) * foldedKernel z u * foldedAmplitude H z u)
      volume a b := by
  let θ := |z.im|
  have hC := continuous_clampedKernel hH ha (show 0 ≤ θ from abs_nonneg _) hz
  have hPair : Continuous (fun u : ℝ => (u,z)) := continuous_id.prodMk continuous_const
  have hU : Continuous (fun u => clampedKernel H a θ z u) :=
    Continuous.comp' (g := fun p : ℝ × ℂ => clampedKernel H a θ p.2 p.1)
      (f := fun u : ℝ => (u,z)) hC hPair
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  have hV := ((continuous_const (y := (cfNorm : ℂ))).mul hU).continuousOn (s := Icc a b)
  apply hV.congr
  intro u hu
  have hEq : clampedKernel H a θ z u = foldedKernel z u * foldedAmplitude H z u := by
    simp only [clampedKernel, clampIm_eq (show |z.im| ≤ θ from le_rfl), max_eq_right hu.1]
  change (cfNorm : ℂ)*foldedKernel z u*foldedAmplitude H z u = (cfNorm : ℂ)*clampedKernel H a θ z u
  rw [hEq, mul_assoc]

theorem coarseExpNorm {z : ℂ} (hz : z.re ≤ 0) : ‖Complex.exp z‖ ≤ 1 := by
  rw [Complex.norm_exp, ← Real.exp_zero]
  exact Real.exp_le_exp.mpr hz

theorem coarseGaussianFactor {z : ℂ} (hz : z.re ≤ 0) :
    Real.exp ((Complex.exp z).im^2/2) ≤ 2 := by
  have ha := (Complex.abs_im_le_norm (Complex.exp z)).trans (coarseExpNorm hz)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hsq
  have hx := Real.exp_le_exp.mpr (show (Complex.exp z).im^2/2 ≤ (1/2 : ℝ) by linarith)
  have h := Real.exp_bound_div_one_sub_of_interval
    (x := (1/2 : ℝ)) (by norm_num) (by norm_num)
  norm_num at h
  exact hx.trans (by simpa using h)

theorem fineExpNorm {z : ℂ} (hz : z.re ≤ Real.log 16+21/100) :
    ‖Complex.exp z‖ ≤ 203/10 := by
  rw [Complex.norm_exp]
  calc
    Real.exp z.re ≤ Real.exp (Real.log 16+21/100) := Real.exp_le_exp.mpr hz
    _ = 16*Real.exp (21/100) := by rw [Real.exp_add, Real.exp_log (by norm_num)]
    _ ≤ 203/10 := by
      have h := Real.exp_bound_div_one_sub_of_interval (x := (21/100 : ℝ))
        (by norm_num) (by norm_num)
      norm_num at h
      linarith

theorem fineGaussianFactor {z : ℂ} (hz : z.re ≤ Real.log 16+21/100)
    (hi : |z.im| ≤ 1/5) :
    Real.exp ((Complex.exp z).im^2/2) ≤ 5000 := by
  have hs := expSector hi
  have ha : |(Complex.exp z).im| ≤ (203/50 : ℝ) := by
    calc
      |(Complex.exp z).im| ≤ (1/5 : ℝ)*‖Complex.exp z‖ := hs
      _ ≤ (203/50 : ℝ) := by
        have ht := mul_le_mul_of_nonneg_left (fineExpNorm hz) (show 0 ≤ (1/5 : ℝ) by norm_num)
        linarith
  have hb := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hb
  have he8 : Real.exp 8 ≤ 3000 := by
    rw [show (8:ℝ) = (8:ℕ)*(1:ℝ) by norm_num, Real.exp_nat_mul]
    have hu : Real.exp 1 ≤ (68/25 : ℝ) := Real.exp_one_lt_d9.le.trans (by norm_num)
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hu 8).trans (by norm_num)
  have hq := Real.exp_bound_div_one_sub_of_interval (x := (1/4 : ℝ))
    (by norm_num) (by norm_num)
  have hx := Real.exp_le_exp.mpr (show (Complex.exp z).im^2/2 ≤ (8+1/4 : ℝ) by linarith)
  rw [Real.exp_add] at hx
  exact hx.trans ((mul_le_mul he8 hq (Real.exp_pos _).le (by norm_num)).trans (by norm_num))

end LowContour


namespace LowContour

noncomputable def complexWitness : ℂ → ℂ := cLiftWitness (calcCoeffs kernelCoeffs) Real.pi

theorem complexWitness_diff : Differentiable ℂ complexWitness :=
  cLiftWitness_differentiable _ _

theorem complexResidual_coarse {z B : ℂ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ 34) (hZ : -32 ≤ z.re) (hRe : z.re ≤ 0)
    (hI : |z.im| ≤ 7/10) (hB : ‖B‖ ≤ 1) :
    ‖complexResidual complexWitness a b B z‖ ≤ 640000000 := by
  have hz : |z.im| < Real.pi/4 := hI.trans_lt (by linarith [Real.pi_gt_three])
  have hW : ∀ w : ℂ, 0 < w.re → |w.im| ≤ (7/10 : ℝ)*‖w‖ →
      ‖complexWitness (Complex.arctan w)‖ ≤ 125553692 := by
    intro w hw h
    exact cKernel_coarse _ (arc_coarse w hw h)
  have h := complexResidualNorm_of_witness hab ha hb hZ hI le_rfl
    ((coarseExpNorm hRe).trans (by norm_num)) (by norm_num) hB
    (coarseGaussianFactor hRe) hW (folded_normalized_integrable ha hab
      complexWitness_diff.continuous hz)
  exact h.trans (by norm_num)

theorem complexResidual_fine {z B : ℂ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ 34) (hZ : -32 ≤ z.re) (hRe : z.re ≤ Real.log 16+21/100)
    (hI : |z.im| ≤ 1/5) (hB : ‖B‖ ≤ 1) :
    ‖complexResidual complexWitness a b B z‖ ≤ 24000000000 := by
  have hz : |z.im| < Real.pi/4 := hI.trans_lt (by linarith [Real.pi_gt_three])
  have hW : ∀ w : ℂ, 0 < w.re → |w.im| ≤ (1/5 : ℝ)*‖w‖ →
      ‖complexWitness (Complex.arctan w)‖ ≤ 2353258 := by
    intro w hw h
    exact cKernel_fine _ (arc_fine w hw h)
  have h := complexResidualNorm_of_witness hab ha hb hZ hI (by norm_num)
    ((fineExpNorm hRe).trans (by norm_num)) (by norm_num) hB
    (fineGaussianFactor hRe hI) hW (folded_normalized_integrable ha hab
      complexWitness_diff.continuous hz)
  exact h.trans (by norm_num)

end LowContour



open Complex Metric
open scoped Real

namespace LowContour

theorem contourRemainderBound {F w : ℂ → ℂ} {c x err : ℂ} {R M B P d : ℝ}
    (hR : 0 ≤ R) (hP : 0 < P) (hd : 0 < d)
    (hF : ∀ z ∈ sphere c R, ‖F z‖ ≤ M) (hB : ‖w x‖ ≤ B)
    (hW : ∀ z ∈ sphere c R, P ≤ ‖w z‖)
    (hD : ∀ z ∈ sphere c R, d ≤ ‖z - x‖)
    (he : err = ((2 * Real.pi * I : ℂ)⁻¹ •
       ∮ z in C(c, R), F z * w x / (w z * (z - x)))) :
    ‖err‖ ≤ R * (M * B / (P * d)) := by
  rw [he]
  refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR ?_
  intro z hz
  rw [norm_div, norm_mul, norm_mul]
  refine div_le_div₀ (mul_nonneg ((norm_nonneg _).trans (hF z hz)) ((norm_nonneg _).trans hB)) ?_ (mul_pos hP hd) ?_
  · exact mul_le_mul (hF z hz) hB (norm_nonneg _) ((norm_nonneg _).trans (hF z hz))
  · exact mul_le_mul (hW z hz) (hD z hz) hd.le (norm_nonneg _)

end LowContour

open Complex Metric Finset
open scoped Real

namespace LowContour

theorem integralPoleSum {ι : Type*} {s : Finset ι} {F : ℂ → ℂ} {c x : ℂ} {R : ℝ}
    (hR : 0 < R) (hF : DiffContOnCl ℂ F (ball c R))
    (hx : x ∈ ball c R) (node weight : ι → ℂ)
    (hn : ∀ i ∈ s, node i ∈ ball c R)
    {K : ℂ → ℂ}
    (hK : ∀ z ∈ sphere c R, K z =
      (z-x)⁻¹ * F z - ∑ i ∈ s, weight i * ((z-node i)⁻¹ * F z)) :
    ((2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(c,R), K z) =
      F x - ∑ i ∈ s, weight i * F (node i) := by
  have poleIntegrable (p : ℂ) (hp : p ∈ ball c R) :
      CircleIntegrable (fun z => (z-p)⁻¹ * F z) c R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine ((continuous_id.sub continuous_const).continuousOn.inv₀ ?_).mul
      (hF.continuousOn_ball.mono sphere_subset_closedBall)
    intro z hz hzero
    have he : z = p := sub_eq_zero.mp hzero
    rw [he] at hz
    exact (not_lt_of_ge (mem_sphere.mp hz).ge) (mem_ball.mp hp)
  have wtIntegrable : ∀ i ∈ s,
      CircleIntegrable (fun z => weight i * ((z-node i)⁻¹ * F z)) c R := by
    intro i hi
    change CircleIntegrable (weight i • fun z => (z-node i)⁻¹ * F z) c R
    exact (poleIntegrable _ (hn i hi)).smul _
  have hs := circleIntegral.integral_fun_sum wtIntegrable
  rw [circleIntegral.integral_congr hR.le hK,
      circleIntegral.integral_sub (poleIntegrable _ hx) (CircleIntegrable.fun_sum s wtIntegrable), hs]
  simp only [smul_sub, Finset.smul_sum]
  have hx' := hF.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hx
  rw [show (fun z : ℂ => (z-x)⁻¹ * F z) = (fun z => (z-x)⁻¹ • F z) by rfl, hx']
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [show (fun z : ℂ => weight i * ((z-node i)⁻¹ * F z)) =
      (fun z => weight i • ((z-node i)⁻¹ • F z)) by rfl, circleIntegral.integral_smul,
      smul_comm]
  rw [hF.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (hn i hi)]
  rfl

end LowContour

open Complex Metric Finset

namespace LowContour

theorem pair_sphere_lower {c z : ℂ} {R a : ℝ} (hz : z ∈ sphere c R) :
    R^2 - a^2 ≤ ‖(z-c)^2 - (a : ℂ)^2‖ := by
  have h := norm_sub_norm_le ((z-c)^2) ((a : ℂ)^2)
  rwa [norm_pow, norm_pow, ← dist_eq_norm, mem_sphere.mp hz,
    Complex.norm_real, Real.norm_eq_abs, sq_abs] at h

theorem pair_center_upper {c x a : ℝ} (hx : |x-c| ≤ |a|) :
    ‖(((x : ℂ)-(c : ℂ))^2 - (a : ℂ)^2)‖ ≤ a^2 := by
  have hsq : (x-c)^2 ≤ a^2 := by
    rw [← sq_abs (x-c), ← sq_abs a]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [← Complex.ofReal_sub, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hsq)]
  rw [neg_sub]; exact sub_le_self _ (sq_nonneg _)

theorem distance_from_mid {c x z : ℂ} {R t : ℝ} (hz : z ∈ sphere c R)
    (hx : ‖x-c‖ ≤ t) : R-t ≤ ‖z-x‖ := by
  have h := norm_sub_norm_le (z-c) (x-c)
  rw [← dist_eq_norm, mem_sphere.mp hz] at h
  rw [sub_sub_sub_cancel_right] at h
  exact (sub_le_sub_left hx R).trans h

end LowContour

open Polynomial Finset

namespace LowContour

noncomputable def fillWeight (S : Finset ℂ) (x a : ℂ) : ℂ :=
  ∏ b ∈ S.erase a, (x-b)/(a-b)

theorem poleFactors (S : Finset ℂ) {x z : ℂ} (hz : z ∉ S) (hzx : z ≠ x) :
    (∏ a ∈ S, (x-a)) / ((∏ a ∈ S, (z-a))*(z-x)) =
      (z-x)⁻¹ - ∑ a ∈ S, fillWeight S x a * (z-a)⁻¹ := by
  classical
  have e (U : Finset ℂ) (a : ℂ) :
      (Lagrange.basis U id a).eval x = fillWeight U x a := by
    rw [Lagrange.basis, eval_prod, fillWeight]
    apply prod_congr rfl
    intro b hb
    simp [Lagrange.basisDivisor, div_eq_mul_inv, mul_comm]
  have hs := congrArg (eval x)
    (Lagrange.sum_basis (s := insert z S) (v := id) Function.injective_id.injOn
      ⟨z, mem_insert_self _ _⟩)
  simp only [eval_finsetSum, eval_one, e] at hs
  rw [sum_insert hz] at hs
  have e0 : fillWeight (insert z S) x z = (∏ a ∈ S, (x-a))/(∏ a ∈ S, (z-a)) := by
    rw [fillWeight, erase_insert_eq_erase, erase_eq_of_notMem hz, prod_div_distrib]
  have ea : (∑ a ∈ S, fillWeight (insert z S) x a) =
      (z-x) * ∑ a ∈ S, fillWeight S x a * (z-a)⁻¹ := by
    rw [mul_sum]
    apply sum_congr rfl
    intro a ha
    have hza : z ≠ a := fun e => hz (e.symm ▸ ha)
    have hze : z ∉ S.erase a := fun hm => hz (mem_erase.mp hm).2
    rw [fillWeight, erase_insert_of_ne hza, prod_insert hze]
    change ((x-z)/(a-z))*fillWeight S x a = _
    have h : (x-z)/(a-z) = (z-x)/(z-a) := by
      rw [show x-z = -(z-x) by ring, show a-z = -(z-a) by ring, neg_div_neg_eq]
    rw [h, div_eq_mul_inv]; ring
  rw [e0, ea] at hs
  have hk : z-x ≠ 0 := sub_ne_zero.mpr hzx
  rw [← div_div, eq_sub_of_add_eq hs, sub_div, one_div,
    mul_div_cancel_left₀ _ hk]

end LowContour

open Complex Metric Finset

namespace LowContour

noncomputable def nodeProduct (S : Finset ℂ) (z : ℂ) : ℂ := ∏ a ∈ S, (z-a)

theorem interpolationError {S : Finset ℂ} {F : ℂ → ℂ} {c x : ℂ} {R M B P d : ℝ}
    (hR : 0 < R) (hF : DiffContOnCl ℂ F (ball c R)) (hx : x ∈ ball c R)
    (hn : ∀ i ∈ S, i ∈ ball c R)
    (hP : 0 < P) (hd : 0 < d)
    (hval : ∀ z ∈ sphere c R, ‖F z‖ ≤ M) (hB : ‖nodeProduct S x‖ ≤ B)
    (hW : ∀ z ∈ sphere c R, P ≤ ‖nodeProduct S z‖) (hD : ∀ z ∈ sphere c R, d ≤ ‖z-x‖) :
    ‖F x - ∑ i ∈ S, fillWeight S x i * F i‖ ≤ R * (M*B/(P*d)) := by
  let K : ℂ → ℂ := fun z => F z * nodeProduct S x / (nodeProduct S z * (z-x))
  have hK : ∀ z ∈ sphere c R, K z =
      (z-x)⁻¹ * F z - ∑ i ∈ S, fillWeight S x i * ((z-i)⁻¹ * F z) := by
    intro z hz
    have noInside : z ∉ ball c R :=
      fun h => (not_lt_of_ge (mem_sphere.mp hz).ge) (mem_ball.mp h)
    have hzS : z ∉ S := fun h => noInside (hn z h)
    have hzx : z ≠ x := fun h => noInside (h ▸ hx)
    calc
      K z = (nodeProduct S x / (nodeProduct S z * (z-x))) * F z := by
        dsimp [K]; simp only [div_eq_mul_inv]; ring
      _ = _ := by
        unfold nodeProduct
        rw [poleFactors S hzS hzx, sub_mul, sum_mul]
        simp_rw [mul_assoc]
  have hid := integralPoleSum hR hF hx id (fillWeight S x) hn hK
  exact contourRemainderBound hR.le hP hd hval hB hW hD hid.symm

end LowContour


namespace LowContour

noncomputable def positiveNode (c : ℂ) : ℝ ↪ ℂ :=
  ⟨fun a => c+(a : ℂ), by
    intro a b h
    have h' := add_left_cancel h
    exact_mod_cast h'⟩

noncomputable def negativeNode (c : ℂ) : ℝ ↪ ℂ :=
  ⟨fun a => c-(a : ℂ), by
    intro a b h
    have h' := sub_right_inj.mp h
    exact_mod_cast h'⟩

noncomputable def joinedNodes (A : Finset ℝ) (c : ℂ) : Finset ℂ :=
  A.map (positiveNode c) ∪ A.map (negativeNode c)

theorem pairedProduct (A : Finset ℝ) (c z : ℂ) (hA : ∀ a ∈ A, 0 < a) :
    nodeProduct (joinedNodes A c) z = ∏ a ∈ A, ((z-c)^2-(a : ℂ)^2) := by
  classical
  have disj : Disjoint (A.map (positiveNode c)) (A.map (negativeNode c)) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨a,ha,haz⟩ := Finset.mem_map.mp hz
    obtain ⟨b,hb,hbz⟩ := Finset.mem_map.mp hz'
    have h : c+(a:ℂ) = c-(b:ℂ) := haz.trans hbz.symm
    have h' : (a:ℂ) = -(b:ℂ) := by
      rw [sub_eq_add_neg] at h
      exact add_left_cancel h
    have h'' : a = -b := by exact_mod_cast h'
    exact (not_le_of_gt (hA _ ha)) (h''.le.trans (neg_nonpos.mpr (hA _ hb).le))
  rw [nodeProduct, joinedNodes, Finset.prod_union disj, Finset.prod_map, Finset.prod_map,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a ha
  change (z - (c+(a:ℂ)))*(z-(c-(a:ℂ))) = _
  ring

end LowContour

namespace LowContour

theorem pairedInterpolationError {A : Finset ℝ} {F : ℂ → ℂ} {c x R M t : ℝ}
    (hR : 0 < R) (ht : 0 ≤ t) (htR : t < R)
    (hF : DiffContOnCl ℂ F (ball (c : ℂ) R)) (hx : |x-c| ≤ t)
    (hA : ∀ a ∈ A, 0 < a ∧ t ≤ a ∧ a < R)
    (hval : ∀ z ∈ sphere (c : ℂ) R, ‖F z‖ ≤ M) :
    ‖F (x : ℂ) - ∑ i ∈ joinedNodes A (c : ℂ),
          fillWeight (joinedNodes A (c : ℂ)) (x : ℂ) i * F i‖ ≤
      R * (M * (∏ a ∈ A, (a^2)) / ((∏ a ∈ A, (R^2-a^2))*(R-t))) := by
  classical
  have hxc : ‖(x : ℂ)-(c:ℂ)‖ ≤ t := by
    rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hxt : (x : ℂ) ∈ ball (c : ℂ) R := by
    rw [mem_ball, dist_eq_norm]
    exact hxc.trans_lt htR
  have hn : ∀ i ∈ joinedNodes A (c : ℂ), i ∈ ball (c : ℂ) R := by
    intro i hi
    rw [joinedNodes, Finset.mem_union] at hi
    rcases hi with hi | hi
    · obtain ⟨a,ha,rfl⟩ := mem_map.mp hi
      have h := hA a ha
      rw [mem_ball, dist_eq_norm]
      change ‖(c : ℂ)+(a:ℂ)-(c:ℂ)‖ < R
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h.1]
      exact h.2.2
    · obtain ⟨a,ha,rfl⟩ := mem_map.mp hi
      have h := hA a ha
      rw [mem_ball, dist_eq_norm]
      change ‖(c : ℂ)-(a:ℂ)-(c:ℂ)‖ < R
      rw [sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h.1]
      exact h.2.2
  have hPos (a : ℝ) (ha : a ∈ A) : 0 < R^2-a^2 := by
    apply sub_pos.mpr
    exact pow_lt_pow_left₀ (hA a ha).2.2 (hA a ha).1.le (by decide)
  have hProd : 0 < ∏ a ∈ A, (R^2-a^2) := Finset.prod_pos hPos
  have hpos (a : ℝ) (ha : a ∈ A) := (hA a ha).1
  have hB : ‖nodeProduct (joinedNodes A (c : ℂ)) (x : ℂ)‖ ≤ ∏ a ∈ A, (a^2) := by
    rw [pairedProduct A _ _ hpos, norm_prod]
    refine Finset.prod_le_prod (fun a ha => norm_nonneg _) ?_
    intro a ha
    apply pair_center_upper
    rw [abs_of_pos (hpos a ha)]
    exact hx.trans (hA a ha).2.1
  have hW : ∀ z ∈ sphere (c : ℂ) R,
      (∏ a ∈ A, (R^2-a^2)) ≤ ‖nodeProduct (joinedNodes A (c : ℂ)) z‖ := by
    intro z hz
    rw [pairedProduct A _ _ hpos, norm_prod]
    exact Finset.prod_le_prod (fun a ha => (hPos a ha).le) fun a ha => pair_sphere_lower hz
  exact interpolationError hR hF hxt hn hProd (sub_pos.mpr htR)
    hval hB hW fun z hz => distance_from_mid hz hxc

end LowContour


namespace LowContour

theorem complexResidual_diff {H : ℂ → ℂ} (hH : Differentiable ℂ H)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (B : ℂ) {z : ℂ} (hs : |z.im| < Real.pi/4) :
    DifferentiableAt ℂ (complexResidual H a b B) z := by
  have hJ := actualFoldedIntegralHolomorphic hH ha hab hs
  have hQ : DifferentiableAt ℂ (fun w => (cfNorm:ℂ)*
      (∫ u in a..b, foldedKernel w u*foldedAmplitude H w u)) z :=
    hJ.const_mul _
  have he : DifferentiableAt ℂ (fun w : ℂ => 1+Complex.exp w^2) z := by fun_prop
  have hLog : 1+Complex.exp z^2 ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    rw [add_re, one_re]
    linarith [exp_sq_re_pos_of_abs_im_lt hs]
  have hL0 : DifferentiableAt ℂ Complex.log (1+Complex.exp z^2) :=
    (Complex.hasDerivAt_log hLog).differentiableAt
  have hL : DifferentiableAt ℂ (fun w : ℂ => Complex.log (1+Complex.exp w^2)) z := by
    simpa only [Function.comp_def] using hL0.comp z he
  have hp : 0 < (Complex.exp z).re :=
    exp_re_pos_of_abs_im_lt (hs.trans (by linarith [Real.pi_pos]))
  have hA : DifferentiableAt ℂ (fun w : ℂ => H (Complex.arctan (Complex.exp w))) z :=
    hH.differentiableAt.comp z ((arcDifferentiable hp).comp z Complex.differentiable_exp.differentiableAt)
  have hZ : DifferentiableAt ℂ (fun _ : ℂ => B) z := by fun_prop
  have hend := ((hQ.sub (hL.div_const (2 : ℂ))).sub hA).sub hZ
  have heq : complexResidual H a b B = (fun w : ℂ => (cfNorm:ℂ)*
      (∫ u in a..b, foldedKernel w u * foldedAmplitude H w u) -
      Complex.log (1+Complex.exp w^2)/2 - H (Complex.arctan (Complex.exp w)) - B) := by
    funext w
    unfold complexResidual
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
  rw [heq]
  exact hend

noncomputable def meshRadii (h : ℝ) (hh : 0 < h) : Finset ℝ :=
  (Finset.range 15).map ⟨fun (j : ℕ) => ((j:ℝ)+1/2)*h, by
    intro i j hij
    have he := (mul_left_inj' hh.ne').mp hij
    exact_mod_cast (add_right_cancel he)⟩

theorem meshRadii_pos {h : ℝ} (hh : 0 < h) {y : ℝ} (hy : y ∈ meshRadii h hh) :
    0 < y ∧ h/2 ≤ y ∧ y ≤ (29/2)*h := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
  have hJ : (j : ℝ) ≤ 14 := by
    have h : j ≤ 14 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact_mod_cast h
  have hj0 : 0 ≤ (j:ℝ) := by positivity
  change 0 < ((j:ℝ)+1/2)*h ∧ h/2 ≤ ((j:ℝ)+1/2)*h ∧ ((j:ℝ)+1/2)*h ≤ (29/2)*h
  constructor
  · exact mul_pos (by linarith) hh
  constructor <;> nlinarith

theorem coarseArithmeticMesh (hh : (0:ℝ) < 1/32) :
    (7/10 : ℝ) * (640000000*(∏ y ∈ meshRadii (1/32) hh, y^2) /
      ((∏ y ∈ meshRadii (1/32) hh, ((7/10:ℝ)^2-y^2))*(7/10-1/64))) <
      (11 : ℝ)/10^9 := by
  simp only [meshRadii, Finset.prod_map, Function.Embedding.coeFn_mk]
  norm_num [Finset.prod_range_succ]

theorem fineArithmeticMesh (hh : (0:ℝ) < 1/128) :
    (1/5 : ℝ) * (24000000000*(∏ y ∈ meshRadii (1/128) hh, y^2) /
      ((∏ y ∈ meshRadii (1/128) hh, ((1/5:ℝ)^2-y^2))*(1/5-1/256))) <
      (11 : ℝ)/10^9 := by
  simp only [meshRadii, Finset.prod_map, Function.Embedding.coeFn_mk]
  norm_num [Finset.prod_range_succ]

end LowContour

#print axioms LowContour.complexResidual_diff
#print axioms LowContour.coarseArithmeticMesh

namespace LowContour

theorem closedDisc_coords {z : ℂ} {c R : ℝ} (hz : z ∈ closedBall (c : ℂ) R) :
    |z.re-c| ≤ R ∧ |z.im| ≤ R := by
  have hn : ‖z-(c:ℂ)‖ ≤ R := by simpa only [dist_eq_norm] using mem_closedBall.mp hz
  constructor
  · exact (by simpa [Complex.sub_re] using (Complex.abs_re_le_norm (z-(c:ℂ))).trans hn)
  · exact (by simpa [Complex.sub_im] using (Complex.abs_im_le_norm (z-(c:ℂ))).trans hn)

theorem concreteCoarseMesh {a b : ℝ} {B : ℂ} {c x : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 34) (hB : ‖B‖ ≤ 1)
    (hLo : -31 ≤ c) (hHi : c ≤ -4) (hx : |x-c| ≤ 1/64) :
    let A := meshRadii (1/32) (by norm_num)
    let S := joinedNodes A (c : ℂ)
    let F := complexResidual complexWitness a b B
    ‖F (x : ℂ) - ∑ i ∈ S, fillWeight S (x : ℂ) i * F i‖ < 11/10^9 := by
  let A := meshRadii (1/32) (by norm_num)
  let F := complexResidual complexWitness a b B
  have hdiff : DiffContOnCl ℂ F (ball (c : ℂ) (7/10)) := by
    refine DifferentiableOn.diffContOnCl_ball (U := closedBall (c : ℂ) (7/10)) ?_ (by rfl)
    intro w hw
    exact (complexResidual_diff complexWitness_diff ha hab B
      ((closedDisc_coords hw).2.trans_lt (by linarith [Real.pi_gt_three]))).differentiableWithinAt
  have hD : ∀ z ∈ sphere (c : ℂ) (7/10), ‖F z‖ ≤ 640000000 := by
    intro z hz
    have hC := closedDisc_coords (sphere_subset_closedBall hz)
    have hR := abs_le.mp hC.1
    exact complexResidual_coarse ha hab hb (by linarith) (by linarith) hC.2 hB
  have hA : ∀ y ∈ A, 0 < y ∧ (1/64 : ℝ) ≤ y ∧ y < 7/10 := by
    intro y hy
    obtain ⟨hp,hl,hu⟩ := meshRadii_pos (by norm_num : (0:ℝ)<1/32) hy
    exact ⟨hp, by linarith, by linarith⟩
  exact (pairedInterpolationError (A := A) (by norm_num) (by norm_num) (by norm_num)
    hdiff hx hA hD).trans_lt (coarseArithmeticMesh (by norm_num))

theorem concreteFineMesh {a b : ℝ} {B : ℂ} {c x : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 34) (hB : ‖B‖ ≤ 1)
    (hLo : -31 ≤ c) (hHi : c ≤ Real.log 16+1/256) (hx : |x-c| ≤ 1/256) :
    let A := meshRadii (1/128) (by norm_num)
    let S := joinedNodes A (c : ℂ)
    let F := complexResidual complexWitness a b B
    ‖F (x : ℂ) - ∑ i ∈ S, fillWeight S (x : ℂ) i * F i‖ < 11/10^9 := by
  let A := meshRadii (1/128) (by norm_num)
  let F := complexResidual complexWitness a b B
  have hdiff : DiffContOnCl ℂ F (ball (c : ℂ) (1/5)) := by
    refine DifferentiableOn.diffContOnCl_ball (U := closedBall (c : ℂ) (1/5)) ?_ (by rfl)
    intro w hw
    exact (complexResidual_diff complexWitness_diff ha hab B
      ((closedDisc_coords hw).2.trans_lt (by linarith [Real.pi_gt_three]))).differentiableWithinAt
  have hD : ∀ z ∈ sphere (c : ℂ) (1/5), ‖F z‖ ≤ 24000000000 := by
    intro z hz
    have hC := closedDisc_coords (sphere_subset_closedBall hz)
    have hR := abs_le.mp hC.1
    exact complexResidual_fine ha hab hb (by linarith) (by linarith) hC.2 hB
  have hA : ∀ y ∈ A, 0 < y ∧ (1/256 : ℝ) ≤ y ∧ y < 1/5 := by
    intro y hy
    obtain ⟨hp,hl,hu⟩ := meshRadii_pos (by norm_num : (0:ℝ)<1/128) hy
    exact ⟨hp, by linarith, by linarith⟩
  exact (pairedInterpolationError (A := A) (by norm_num) (by norm_num) (by norm_num)
    hdiff hx hA hD).trans_lt (fineArithmeticMesh (by norm_num))

end LowContour

#print axioms LowContour.concreteCoarseMesh
#print axioms LowContour.concreteFineMesh

open Finset
namespace LowContour

noncomputable def plusNode (c : ℂ) : ℝ ↪ ℂ :=
  ⟨fun a => c+(a:ℂ), by
    intro a b h
    exact Complex.ofReal_injective (add_left_cancel h)⟩
noncomputable def minusNode (c : ℂ) : ℝ ↪ ℂ :=
  ⟨fun a => c-(a:ℂ), by
    intro a b h
    exact Complex.ofReal_injective (sub_right_inj.mp h)⟩

noncomputable def posNegNodes (A : Finset ℝ) (c : ℂ) :=
 (A.map (plusNode c)) ∪ (A.map (minusNode c))

theorem pairDisj (A : Finset ℝ) (c : ℂ) (hp : ∀ a ∈ A, 0 < a) :
    Disjoint (A.map (plusNode c)) (A.map (minusNode c)) := by
  classical
  refine Finset.disjoint_left.mpr ?_
  intro z h1 h2
  obtain ⟨a,ha,ea⟩ := Finset.mem_map.mp h1
  obtain ⟨b,hb,eb⟩ := Finset.mem_map.mp h2
  have h : c+(a:ℂ) = c-(b:ℂ) := ea.trans eb.symm
  rw [sub_eq_add_neg] at h
  have h' : a = -b := by exact_mod_cast (add_left_cancel h)
  linarith [hp a ha,hp b hb]

theorem erasePosNeg {A : Finset ℝ} {a : ℝ} (ha : a ∈ A) (c : ℂ)
    (hp : ∀ z ∈ A, 0 < z) :
    ((posNegNodes A c).erase (plusNode c a)) =
      (insert (minusNode c a) (posNegNodes (A.erase a) c)) := by
  classical
  have hdis := pairDisj A c hp
  have hpc : plusNode c a ∈ A.map (plusNode c) := Finset.mem_map.mpr ⟨a,ha,rfl⟩
  have hnc : minusNode c a ∈ A.map (minusNode c) := Finset.mem_map.mpr ⟨a,ha,rfl⟩
  have hn := Finset.disjoint_left.mp hdis hpc
  ext z
  simp only [posNegNodes, Finset.mem_erase, Finset.mem_union, Finset.mem_insert, Finset.mem_map] 
  constructor
  · rintro ⟨hne, ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩⟩
    · exact Or.inr (Or.inl ⟨q,⟨fun h => hne (congrArg (plusNode c) h),hq⟩,rfl⟩)
    · by_cases h : q=a
      · exact Or.inl (congrArg (minusNode c) h)
      · exact Or.inr (Or.inr ⟨q,⟨h,hq⟩,rfl⟩)
  · rintro (rfl | ⟨q,⟨hne,hq⟩,rfl⟩ | ⟨q,⟨hne,hq⟩,rfl⟩)
    · exact ⟨fun e => hn (e ▸ hnc), Or.inr ⟨a,ha,rfl⟩⟩
    · exact ⟨fun e => hne ((plusNode c).injective e), Or.inl ⟨q,hq,rfl⟩⟩
    · have hq' : minusNode c q ∈ A.map (minusNode c) := Finset.mem_map.mpr ⟨q,hq,rfl⟩
      exact ⟨fun e => hn (e ▸ hq'), Or.inr ⟨q,hq,rfl⟩⟩
theorem eraseNegPos {A : Finset ℝ} {a : ℝ} (ha : a ∈ A) (c : ℂ)
    (hp : ∀ z ∈ A, 0 < z) :
    ((posNegNodes A c).erase (minusNode c a)) =
      (insert (plusNode c a) (posNegNodes (A.erase a) c)) := by
  classical
  have hdis := pairDisj A c hp
  have hpc : plusNode c a ∈ A.map (plusNode c) := Finset.mem_map.mpr ⟨a,ha,rfl⟩
  have hnc : minusNode c a ∈ A.map (minusNode c) := Finset.mem_map.mpr ⟨a,ha,rfl⟩
  have hn := Finset.disjoint_left.mp hdis.symm hnc
  ext z
  simp only [posNegNodes, Finset.mem_erase, Finset.mem_union, Finset.mem_insert, Finset.mem_map]
  constructor
  · rintro ⟨hne, ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩⟩
    · by_cases h : q=a
      · exact Or.inl (congrArg (plusNode c) h)
      · exact Or.inr (Or.inl ⟨q,⟨h,hq⟩,rfl⟩)
    · exact Or.inr (Or.inr ⟨q,⟨fun h => hne (congrArg (minusNode c) h),hq⟩,rfl⟩)
  · rintro (rfl | ⟨q,⟨hne,hq⟩,rfl⟩ | ⟨q,⟨hne,hq⟩,rfl⟩)
    · exact ⟨fun e => hn (e ▸ hpc), Or.inl ⟨a,ha,rfl⟩⟩
    · have hq' : plusNode c q ∈ A.map (plusNode c) := Finset.mem_map.mpr ⟨q,hq,rfl⟩
      exact ⟨fun e => hn (e ▸ hq'), Or.inl ⟨q,hq,rfl⟩⟩
    · exact ⟨fun e => hne ((minusNode c).injective e), Or.inr ⟨q,hq,rfl⟩⟩

theorem productPosNeg {M : Type*} [CommMonoid M] (A : Finset ℝ) (c : ℂ)
    (hp : ∀ z ∈ A, 0 < z) (f : ℂ → M) :
      (∏ x ∈ posNegNodes A c, f x) =
      ∏ q ∈ A, (f (plusNode c q) * f (minusNode c q)) := by
  classical
  rw [posNegNodes, Finset.prod_union (pairDisj A c hp), Finset.prod_map, Finset.prod_map,
    Finset.prod_mul_distrib]
end LowContour
#print axioms LowContour.erasePosNeg
#print axioms LowContour.eraseNegPos
#print axioms LowContour.productPosNeg
open Finset
namespace LowContour

def pairDenZ (r : ℕ) : ℤ :=
  (2*(r:ℤ)+1) * ∏ q ∈ (Finset.range 15).erase r,
    |(q:ℤ)*(q+1)-(r:ℤ)*(r+1)|

theorem pairDenZ_eq : ∀ r : Fin 15, pairDenZ r =
    (((14-r.val).factorial*(15+r.val).factorial : ℕ):ℤ) := by decide +kernel

theorem pairDenR_eq (r : ℕ) (hr : r < 15) :
    (2*(r:ℝ)+1) * (∏ q ∈ (Finset.range 15).erase r,
    |((q:ℝ)+1/2)^2-((r:ℝ)+1/2)^2|) =
    (((14-r).factorial*(15+r).factorial : ℕ):ℝ) := by
  have h := congrArg (fun x:ℤ => (x:ℝ)) (pairDenZ_eq ⟨r,hr⟩)
  change (pairDenZ r : ℝ) = _ at h
  simp only [pairDenZ] at h
  push_cast [Int.cast_prod, Int.cast_abs] at h
  push_cast
  rw [← h]
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  congr 1
  ring

theorem normalized_pair_prod {z : ℝ} (hz : |z| ≤ 1/2) (q : ℕ) :
    |(z-((q:ℝ)+1/2))*(z+((q:ℝ)+1/2))| ≤ ((q:ℝ)+1/2)^2 := by
  have hq : (0:ℝ) ≤ q := Nat.cast_nonneg _
  have hm := abs_le.mp hz
  rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
  nlinarith [sq_nonneg z]

theorem normalized_last_pair {z a : ℝ} (hz : |z| ≤ 1/2) (ha : 1/2 ≤ a) :
    |z-a|+|z+a| = 2*a := by
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
  ring

end LowContour
#print axioms LowContour.pairDenR_eq
namespace LowContour

theorem meshScaleCancel (c h x a b : ℂ) (hh : h ≠ 0) :
    ((c+h*x)-(c+h*b))/((c+h*a)-(c+h*b)) = (x-b)/(a-b) := by
  have hx : (c+h*x)-(c+h*b)=h*(x-b) := by ring
  have ha : (c+h*a)-(c+h*b)=h*(a-b) := by ring
  rw [hx,ha,mul_div_mul_left _ _ hh]

theorem pairedNormalizedMag (x a b sg : ℝ) (hs : sg ^ 2 = 1) :
    ‖((x : ℂ) - (b : ℂ)) / (((sg * a : ℝ) : ℂ) - (b : ℂ)) *
      (((x : ℂ) + (b : ℂ)) / (((sg * a : ℝ) : ℂ) + (b : ℂ)))‖ =
       |x ^ 2 - b ^ 2| / |a ^ 2 - b ^ 2| := by
  rw [div_mul_div_comm]
  have hn : ((x:ℂ)-(b:ℂ))*((x:ℂ)+(b:ℂ)) = ((x^2-b^2:ℝ):ℂ) := by
    push_cast
    ring
  have hd : (((sg*a:ℝ):ℂ)-(b:ℂ))*(((sg*a:ℝ):ℂ)+(b:ℂ)) = ((a^2-b^2:ℝ):ℂ) := by
    have hr : (sg*a-b)*(sg*a+b)=a^2-b^2 := by
      calc _ = sg^2*a^2-b^2 := by ring
           _ = _ := by rw [hs,one_mul]
    push_cast at hr ⊢
    exact_mod_cast hr
  rw [hn,hd,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]

end LowContour
open Finset
namespace LowContour

noncomputable def localWeight (A : Finset ℝ) (x : ℝ) (v : ℂ) : ℂ :=
  ∏ w ∈ (posNegNodes A 0).erase v, ((x:ℂ)-w)/(v-w)

theorem localWeight_pos (A : Finset ℝ) (x : ℝ) {a : ℝ}
    (ha : a ∈ A) (hp : ∀ z ∈ A, 0 < z) :
    ‖localWeight A x (plusNode 0 a)‖ =
     (|x+a|/(2*a)) * ∏ q ∈ A.erase a, |x^2-q^2|/|a^2-q^2| := by
  classical
  have hn : minusNode 0 a ∉ posNegNodes (A.erase a) 0 := by
    intro h
    simp only [posNegNodes, Finset.mem_union, Finset.mem_map, Finset.mem_erase] at h
    rcases h with ⟨q,h,e⟩|⟨q,h,e⟩
    · have ha' : minusNode 0 a ∈ A.map (minusNode 0) := Finset.mem_map.mpr ⟨a,ha,rfl⟩
      have hq' : minusNode 0 a ∈ A.map (plusNode 0) := Finset.mem_map.mpr ⟨q,h.2,e⟩
      exact Finset.disjoint_left.mp (pairDisj A 0 hp) hq' ha'
    · exact h.1 ((minusNode 0).injective e)
  rw [localWeight,erasePosNeg ha 0 hp, Finset.prod_insert hn,
      productPosNeg _ _ (fun z hz => hp z (Finset.mem_of_mem_erase hz)),
      norm_mul,norm_prod]
  have hOne : ‖((x:ℂ)-minusNode 0 a)/(plusNode 0 a - minusNode 0 a)‖ =
      |x+a|/(2*a) := by
    change ‖((x:ℂ)-(0-(a:ℂ)))/((0+(a:ℂ))-(0-(a:ℂ)))‖ = _
    simp only [zero_sub,zero_add,sub_neg_eq_add,norm_div,← Complex.ofReal_add,
              Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_pos (show 0 < a+a by linarith [hp a ha]),two_mul]
  rw [hOne]
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  have hh := pairedNormalizedMag x a q 1 (by norm_num)
  simpa [plusNode,minusNode,sub_neg_eq_add] using hh

theorem localWeight_neg (A : Finset ℝ) (x : ℝ) {a : ℝ}
    (ha : a ∈ A) (hp : ∀ z ∈ A, 0 < z) :
    ‖localWeight A x (minusNode 0 a)‖ =
     (|x-a|/(2*a)) * ∏ q ∈ A.erase a, |x^2-q^2|/|a^2-q^2| := by
  classical
  have hn : plusNode 0 a ∉ posNegNodes (A.erase a) 0 := by
    intro h
    simp only [posNegNodes, Finset.mem_union, Finset.mem_map, Finset.mem_erase] at h
    rcases h with ⟨q,h,e⟩|⟨q,h,e⟩
    · exact h.1 ((plusNode 0).injective e)
    · have ha' : plusNode 0 a ∈ A.map (plusNode 0) := Finset.mem_map.mpr ⟨a,ha,rfl⟩
      have hq' : plusNode 0 a ∈ A.map (minusNode 0) := Finset.mem_map.mpr ⟨q,h.2,e⟩
      exact Finset.disjoint_left.mp (pairDisj A 0 hp) ha' hq'
  rw [localWeight,eraseNegPos ha 0 hp, Finset.prod_insert hn,
      productPosNeg _ _ (fun z hz => hp z (Finset.mem_of_mem_erase hz)),
      norm_mul,norm_prod]
  have hOne : ‖((x:ℂ)-plusNode 0 a)/(minusNode 0 a - plusNode 0 a)‖ =
      |x-a|/(2*a) := by
    change ‖((x:ℂ)-(0+(a:ℂ)))/((0-(a:ℂ))-(0+(a:ℂ)))‖ = _
    simp only [zero_sub,zero_add,norm_div,← Complex.ofReal_neg,← Complex.ofReal_sub,
              Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_neg (show -a-a < 0 by linarith [hp a ha])]
    ring
  rw [hOne]
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  have hh := pairedNormalizedMag x a q (-1) (by norm_num)
  simpa [plusNode,minusNode,sub_neg_eq_add] using hh

theorem localWeight_pair (A : Finset ℝ) {x a : ℝ} (hx : |x| ≤ 1/2) (ha0 : 1/2 ≤ a)
    (ha : a ∈ A) (hp : ∀ z ∈ A, 0 < z) :
    ‖localWeight A x (plusNode 0 a)‖ + ‖localWeight A x (minusNode 0 a)‖ =
      ∏ q ∈ A.erase a, |x^2-q^2|/|a^2-q^2| := by
  rw [localWeight_pos A x ha hp, localWeight_neg A x ha hp, ←add_mul, ←add_div,
      add_comm |x+a| _, normalized_last_pair hx ha0, div_self, one_mul]
  positivity

end LowContour
#print axioms LowContour.localWeight_pair

namespace LowContour
open Finset

def nrQ (q : ℕ) : ℚ := (q:ℚ)+1/2

def pairMajQ (j : ℕ) : ℚ :=
  ∏ q ∈ (range 15).erase j, ((nrQ q)^2/|(nrQ j)^2-(nrQ q)^2|)

theorem normalizedMajorantExact :
    (∑ j ∈ range 15, pairMajQ j) = 2165115508033649/1125899906842624 := by
  decide +kernel

theorem normalizedMajorantReal :
    (∑ j ∈ range 15, ∏ q ∈ (range 15).erase j,
      (((q:ℝ)+1/2)^2/|((j:ℝ)+1/2)^2-((q:ℝ)+1/2)^2|)) =
      2165115508033649/1125899906842624 := by
  have h := congrArg (fun z:ℚ => (z:ℝ)) normalizedMajorantExact
  simp only [pairMajQ,nrQ] at h
  push_cast [Rat.cast_sum, Rat.cast_prod, Rat.cast_abs] at h
  exact h
end LowContour
#print axioms LowContour.normalizedMajorantReal
namespace LowContour
open Finset

noncomputable def nrEmb : ℕ ↪ ℝ :=
  ⟨fun q => (q:ℝ)+1/2, by
    intro a b h
    have h' : (a:ℝ) = b := add_right_cancel h
    exact_mod_cast h'⟩

noncomputable def normalizedRadii := (Finset.range 15).map nrEmb

theorem normalizedRadii_lower (a : ℝ) (h : a ∈ normalizedRadii) : 1/2 ≤ a := by
  obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp h
  change 1/2 ≤ (q:ℝ)+1/2
  linarith [show (0:ℝ) ≤ q by positivity]

theorem normalizedAbsSum {x : ℝ} (hx : |x| ≤ 1/2) :
    (∑ i ∈ posNegNodes normalizedRadii 0, ‖localWeight normalizedRadii x i‖) ≤
      2165115508033649/1125899906842624 := by
  classical
  have hp (z : ℝ) (hz : z ∈ normalizedRadii) : 0 < z :=
    lt_of_lt_of_le (by norm_num) (normalizedRadii_lower z hz)
  rw [posNegNodes, Finset.sum_union (pairDisj _ _ hp), Finset.sum_map, Finset.sum_map,
      ←Finset.sum_add_distrib]
  simp_rw [← normalizedMajorantReal]
  change (∑ a ∈ normalizedRadii, _) ≤ _
  rw [normalizedRadii, Finset.sum_map]
  apply Finset.sum_le_sum
  intro j hj
  have hj' : nrEmb j ∈ normalizedRadii := Finset.mem_map.mpr ⟨j,hj,rfl⟩
  change ‖localWeight normalizedRadii x (plusNode 0 (nrEmb j))‖ +
    ‖localWeight normalizedRadii x (minusNode 0 (nrEmb j))‖ ≤ _
  rw [localWeight_pair _ hx (normalizedRadii_lower _ hj') hj' hp, normalizedRadii,
      ← Finset.map_erase, Finset.prod_map]
  apply Finset.prod_le_prod (fun q hq => div_nonneg (abs_nonneg _) (abs_nonneg _))
  intro q hq
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  change |x^2-((q:ℝ)+1/2)^2| ≤ ((q:ℝ)+1/2)^2
  convert normalized_pair_prod hx q using 1 <;> ring_nf
end LowContour
#print axioms LowContour.normalizedAbsSum
namespace LowContour
open Finset

noncomputable def affineEmb (c h : ℂ) (hh : h ≠ 0) : ℂ ↪ ℂ :=
  ⟨fun z => c+h*z, by
    intro x y e
    exact (mul_right_inj' hh).mp (add_left_cancel e)⟩

noncomputable def generalWeight (S : Finset ℂ) (x a : ℂ) : ℂ :=
  ∏ b ∈ S.erase a, (x-b)/(a-b)

theorem generalWeight_affine (S : Finset ℂ) (c h x a : ℂ) (hh : h ≠ 0) :
    generalWeight (S.map (affineEmb c h hh)) (affineEmb c h hh x) (affineEmb c h hh a) =
    generalWeight S x a := by
  classical
  rw [generalWeight,generalWeight,← Finset.map_erase, Finset.prod_map]
  apply Finset.prod_congr rfl
  intro b hb
  exact meshScaleCancel c h x a b hh

noncomputable def localScaledRadii (h : ℝ) (hh : 0 < h) :=
    normalizedRadii.map ⟨fun z => h*z, fun _ _ hEq => (mul_right_inj' hh.ne').mp hEq⟩

theorem affineNodes (c : ℝ) {h : ℝ} (hh : 0 < h) :
    (posNegNodes normalizedRadii 0).map
      (affineEmb (c:ℂ) (h:ℂ) (by exact_mod_cast hh.ne')) =
      posNegNodes (localScaledRadii h hh) (c:ℂ) := by
  classical
  rw [posNegNodes,posNegNodes,map_union,localScaledRadii,Finset.map_map,Finset.map_map,Finset.map_map,Finset.map_map]
  congr 1
  · exact congrArg (fun e => normalizedRadii.map e) (by
      ext a
      change (c:ℂ)+(h:ℂ)*(0+(a:ℂ))=(c:ℂ)+((h*a:ℝ):ℂ)
      push_cast
      simp)
  · exact congrArg (fun e => normalizedRadii.map e) (by
      ext a
      change (c:ℂ)+(h:ℂ)*(0-(a:ℂ))=(c:ℂ)-((h*a:ℝ):ℂ)
      push_cast
      ring)
end LowContour
#print axioms LowContour.generalWeight_affine
#print axioms LowContour.affineNodes
namespace LowContour
open Finset

theorem scaledAbsSum {c h x : ℝ} (hh : 0 < h) (hx : |x-c| ≤ h/2) :
    (∑ i ∈ posNegNodes (localScaledRadii h hh) (c:ℂ),
      ‖generalWeight (posNegNodes (localScaledRadii h hh) (c:ℂ)) (x:ℂ) i‖) ≤
        2165115508033649/1125899906842624 := by
  classical
  let z : ℝ := (x-c)/h
  have hc : c+h*z=x := by
    dsimp [z]
    field_simp [hh.ne']
    ring
  have hz : |z| ≤ 1/2 := by
    dsimp [z]
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
    linarith
  have hcc : affineEmb (c:ℂ) (h:ℂ) (by exact_mod_cast hh.ne') (z:ℂ)=(x:ℂ) := by
    change (c:ℂ)+(h:ℂ)*(z:ℂ)=(x:ℂ)
    exact_mod_cast hc
  rw [← hcc, ←affineNodes c hh, Finset.sum_map]
  simp_rw [generalWeight_affine]
  exact normalizedAbsSum hz
end LowContour
#print axioms LowContour.scaledAbsSum
namespace LowContour

theorem localScaledRadii_eq {h : ℝ} (hh : 0 < h) :
    localScaledRadii h hh = meshRadii h hh := by
  rw [localScaledRadii, normalizedRadii, meshRadii, Finset.map_map]
  apply congrArg (fun e => (Finset.range 15).map e)
  ext j
  change h*((j:ℝ)+1/2) = ((j:ℝ)+1/2)*h
  exact mul_comm _ _

theorem fillWeightSum_bound {c h x : ℝ} (hh : 0 < h) (hx : |x-c| ≤ h/2) :
    (∑ i ∈ joinedNodes (meshRadii h hh) (c : ℂ),
      ‖fillWeight (joinedNodes (meshRadii h hh) (c : ℂ)) (x:ℂ) i‖) ≤
        2165115508033649/1125899906842624 := by
  have k := scaledAbsSum hh hx
  rw [localScaledRadii_eq hh] at k
  exact k

theorem fillMeshValue_bound {F : ℂ → ℂ} {c h x b : ℝ} (hh : 0 < h) (hx : |x-c| ≤ h/2) (hb : 0 ≤ b)
    (hF : ∀ i ∈ joinedNodes (meshRadii h hh) (c:ℂ), ‖F i‖ ≤ b) :
    ‖∑ i ∈ joinedNodes (meshRadii h hh) (c:ℂ),
      fillWeight (joinedNodes (meshRadii h hh) (c:ℂ)) (x:ℂ) i * F i‖ ≤
         2165115508033649/1125899906842624*b := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  refine (Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hF i hi) (norm_nonneg _))).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (fillWeightSum_bound hh hx) hb

end LowContour
#print axioms LowContour.fillMeshValue_bound
namespace LowContour

theorem uniformFromNodes {F : ℂ → ℂ} {c h x : ℝ} (hh : 0 < h) (hx : |x-c| ≤ h/2)
    (hVal : ∀ i ∈ joinedNodes (meshRadii h hh) (c:ℂ), ‖F i‖ ≤ 53/10^10)
    (hErr :
      ‖F (x:ℂ) - ∑ i ∈ joinedNodes (meshRadii h hh) (c:ℂ),
       fillWeight (joinedNodes (meshRadii h hh) (c:ℂ)) (x:ℂ) i * F i‖ < 11/10^9) :
    ‖F (x:ℂ)‖ < 22/10^9 := by
  let V : ℂ := ∑ i ∈ joinedNodes (meshRadii h hh) (c:ℂ),
       fillWeight (joinedNodes (meshRadii h hh) (c:ℂ)) (x:ℂ) i * F i
  change ‖F (x:ℂ)-V‖ < _ at hErr
  have hhV : ‖V‖ ≤ 2165115508033649/1125899906842624*((53:ℝ)/10^10) :=
    fillMeshValue_bound hh hx (by norm_num) hVal
  calc
    ‖F (x:ℂ)‖ = ‖(F (x:ℂ)-V)+V‖ := by rw [sub_add_cancel]
    _ ≤ ‖F (x:ℂ)-V‖+‖V‖ := norm_add_le _ _
    _ < 22/10^9 := by linarith

end LowContour
#print axioms LowContour.uniformFromNodes
namespace LowContour
open Finset

theorem meshEnumerated {c h z : ℝ} {j m : ℕ} (hh : 0 < h) (hj : j < m)
    (hc : c=z+((j:ℝ)+29/2)*h)
    {i : ℂ} (hi : i ∈ joinedNodes (meshRadii h hh) (c:ℂ)) :
    ∃ p:ℕ, p < m+29 ∧ i = ((z+(p:ℝ)*h:ℝ):ℂ) := by
  rw [joinedNodes, Finset.mem_union] at hi
  rcases hi with hi|hi
  · obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp ha
    have hq' := Finset.mem_range.mp hq
    refine ⟨j+15+q,by omega,?_⟩
    have eq : c+((q:ℝ)+1/2)*h = z+((j+15+q:ℕ):ℝ)*h := by
      rw [hc]; push_cast; ring
    change (c:ℂ)+(((q:ℝ)+1/2)*h:ℝ) = _
    exact_mod_cast eq
  · obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp ha
    have hq' := Finset.mem_range.mp hq
    have hle : q ≤ j+14 := by omega
    refine ⟨j+14-q,by omega,?_⟩
    have eq : c-((q:ℝ)+1/2)*h = z+((j+14-q:ℕ):ℝ)*h := by
      rw [hc, Nat.cast_sub hle]
      push_cast; ring
    change (c:ℂ)-(((q:ℝ)+1/2)*h:ℝ) = _
    exact_mod_cast eq

end LowContour
#print axioms LowContour.meshEnumerated
set_option maxRecDepth 4096
namespace A344388.GridCover
open Real Finset
theorem log16upper : Real.log 16 < 89/32 := by
 apply (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ)<16)).2
 have h:=Real.sum_le_exp_of_nonneg (x:=(89/32:ℝ)) (by norm_num) 10
 norm_num [Finset.sum_range_succ, Nat.factorial] at h
 linarith
theorem panel (x:ℝ) (n:ℕ) (hn:0<n) (hx:0≤x) (hxn:x≤n) :
 ∃ j:ℕ, j<n ∧ (j:ℝ)≤x ∧ x≤j+1 := by
 by_cases he:x=(n:ℝ)
 · use n-1
   have hi:n-1+1=n:=by omega
   have hcast:((n-1:ℕ):ℝ)+1=n:=by exact_mod_cast hi
   exact ⟨by omega,by linarith,by linarith⟩
 · use ⌊x⌋₊
   have hj:=Nat.floor_le hx
   have h:=Nat.lt_floor_add_one x
   have lt:x<(n:ℝ):=lt_of_le_of_ne hxn he
   exact ⟨by exact_mod_cast (lt_of_le_of_lt hj lt), hj,h.le⟩
def ci (j e:ℕ):ℤ := -4024+4*(j:ℤ)+4*(e:ℤ)
def fi (j e:ℕ):ℤ := -526+(j:ℤ)+(e:ℤ)
theorem covers (s:ℝ) (hs:s∈Set.Icc (-31:ℝ) (Real.log 16)) :
 (∃j:ℕ, j<864 ∧ ((ci j 14:ℤ):ℝ)/128≤s ∧ s≤((ci j 15:ℤ):ℝ)/128) ∨
 (∃j:ℕ, j<868 ∧ ((fi j 14:ℤ):ℝ)/128≤s ∧ s≤((fi j 15:ℤ):ℝ)/128) := by
 rcases hs with ⟨hl,hu⟩
 by_cases h:s≤-4
 · left
   obtain ⟨j,hj,h1,h2⟩:=panel (32*(s+31)) 864 (by decide) (by linarith) (by push_cast; linarith)
   refine ⟨j,hj,?_,?_⟩ <;> norm_num [ci] <;> linarith
 · right
   have hu':s≤89/32:=hu.trans log16upper.le
   obtain ⟨j,hj,h1,h2⟩:=panel (128*(s+4)) 868 (by decide) (by linarith) (by push_cast; linarith)
   refine ⟨j,hj,?_,?_⟩ <;> norm_num [fi] <;> linarith
theorem coarse_nodes_iff (i:ℤ) :
 (∃j e:ℕ, j<864 ∧ e<30 ∧ i=ci j e) ↔ ∃ p:ℕ,p<893 ∧ i= -4024+4*(p:ℤ) := by
 constructor
 · rintro ⟨j,e,hj,he,rfl⟩
   exact ⟨j+e,by omega,by simp [ci]; ring⟩
 · rintro ⟨p,hp,rfl⟩
   refine ⟨min p 863,p-min p 863,by omega,by omega,?_⟩
   unfold ci
   omega
theorem fine_nodes_iff (i:ℤ) :
 (∃j e:ℕ, j<868 ∧ e<30 ∧ i=fi j e) ↔ (-526:ℤ) ≤ i ∧ i ≤ 370 := by
 constructor
 · rintro ⟨j,e,hj,he,rfl⟩
   unfold fi; omega
 · rintro ⟨hl,hu⟩
   let p:ℕ:=(i+526).toNat
   have e:(p:ℤ)=i+526:=Int.toNat_of_nonneg (by omega)
   exact ⟨min p 867,p-min p 867,by omega,by omega,by unfold fi;omega⟩
#print axioms covers
#print axioms coarse_nodes_iff
#print axioms fine_nodes_iff
end A344388.GridCover
namespace LowContour
open A344388.GridCover

theorem allTruncatedFromGrid {a b : ℝ} {B : ℂ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 34) (hB : ‖B‖ ≤ 1)
    (hcoarse : ∀ p : ℕ, p < 893 →
      ‖complexResidual complexWitness a b B (((-4024:ℝ)/128+(p:ℝ)/32:ℝ):ℂ)‖ ≤ 53/10^10)
    (hfine : ∀ p : ℕ, p < 897 →
      ‖complexResidual complexWitness a b B (((-526:ℝ)/128+(p:ℝ)/128:ℝ):ℂ)‖ ≤ 53/10^10)
    {x : ℝ} (hx : x ∈ Set.Icc (-31:ℝ) (Real.log 16)) :
    ‖complexResidual complexWitness a b B (x:ℂ)‖ < 22/10^9 := by
  rcases covers x hx with ⟨j,hj,hx₁,hx₂⟩ | ⟨j,hj,hx₁,hx₂⟩
  · let c : ℝ := -4024/128 + ((j:ℝ)+29/2)*(1/32)
    have hh : (0:ℝ) < 1/32 := by norm_num
    have hbetween : |x-c| ≤ 1/64 := by
      rw [abs_le]
      norm_num [ci] at hx₁ hx₂
      dsimp [c]
      constructor <;> linarith
    have hc₁ : -31 ≤ c := by
      dsimp [c]
      linarith [show (0:ℝ) ≤ j by positivity]
    have hc₂ : c ≤ -4 := by
      have hJ : (j:ℝ) ≤ 863 := by exact_mod_cast (show j ≤ 863 by omega)
      dsimp [c]
      linarith
    apply uniformFromNodes hh (by norm_num; exact hbetween) _ (concreteCoarseMesh ha hab hb hB hc₁ hc₂ hbetween)
    intro i hi
    obtain ⟨p,hp,rfl⟩ := meshEnumerated (z:=(-4024:ℝ)/128) hh hj (show c=(-4024:ℝ)/128+((j:ℝ)+29/2)*(1/32) by rfl) hi
    simpa [div_eq_mul_inv] using hcoarse p (by omega)
  · let c : ℝ := -526/128 + ((j:ℝ)+29/2)*(1/128)
    have hh : (0:ℝ) < 1/128 := by norm_num
    have hbetween : |x-c| ≤ 1/256 := by
      rw [abs_le]
      norm_num [fi] at hx₁ hx₂
      dsimp [c]
      constructor <;> linarith
    have hc₁ : -31 ≤ c := by
      dsimp [c]
      linarith [show (0:ℝ) ≤ j by positivity]
    have hc₂ : c ≤ Real.log 16+1/256 := by
      linarith [(abs_le.mp hbetween).1,hx.2]
    apply uniformFromNodes hh (by norm_num; exact hbetween) _ (concreteFineMesh ha hab hb hB hc₁ hc₂ hbetween)
    intro i hi
    obtain ⟨p,hp,rfl⟩ := meshEnumerated (z:=(-526:ℝ)/128) hh hj (show c=(-526:ℝ)/128+((j:ℝ)+29/2)*(1/128) by rfl) hi
    simpa [div_eq_mul_inv] using hfine p (by omega)
end LowContour
#print axioms LowContour.allTruncatedFromGrid
