import FullLowVerified
import OMAStatements.S_oeis_a344388
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.UniformSpace.UniformApproximation

section

open Filter
open scoped Topology

namespace A344388Det

def b : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | n + 3 => b (n + 2) * b n + b (n + 1)

lemma b_pos4 (n : ℕ) (hn : 4 ≤ n) : 0 < b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 7
    · have e : n = 4 ∨ n = 5 ∨ n = 6 := by omega
      rcases e with rfl | rfl | rfl <;> decide
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n-3, by omega⟩
      have hp := ih (k+1) (by omega) (by omega)
      rw [b]
      omega

noncomputable def u (r : ℝ) (n : ℕ) : ℝ := Real.log (b n : ℝ) / r^n
noncomputable def w (r : ℝ) (n : ℕ) : ℝ := u r n + u r (n+1) + r^3*u r (n+2)

lemma log_lower_step (n : ℕ) (hn : 4 ≤ n) :
    Real.log (b n : ℝ) + Real.log (b (n+2) : ℝ) ≤ Real.log (b (n+3) : ℝ) := by
  have h1 : 0 < (b n : ℝ) := by exact_mod_cast b_pos4 n hn
  have h2 : 0 < (b (n+2) : ℝ) := by exact_mod_cast b_pos4 (n+2) (by omega)
  rw [← Real.log_mul h1.ne' h2.ne']
  apply Real.log_le_log (mul_pos h1 h2)
  rw [b]
  push_cast
  nlinarith [show 0 ≤ (b (n+1) : ℝ) by positivity]

lemma w_mono_step (r : ℝ) (hr : 1 < r) (hp : r^3=r^2+1) (n : ℕ)
    (hn : 4 ≤ n) : w r n ≤ w r (n+1) := by
  have hp0 : 0 < r := lt_trans zero_lt_one hr
  have h3 : r^3 * u r (n+3) = Real.log (b (n+3) : ℝ) / r^n := by
    unfold u
    rw [pow_add]
    field_simp
  have h2 : r^2 * u r (n+2) = Real.log (b (n+2) : ℝ) / r^n := by
    unfold u
    rw [pow_add]
    field_simp
  have huv : u r n + r^2*u r (n+2) ≤ r^3*u r (n+3) := by
    rw [h2,h3,u,← add_div]
    exact div_le_div_of_nonneg_right (log_lower_step n hn) (by positivity)
  unfold w
  change u r n + u r (n+1) + r^3*u r (n+2) ≤ u r (n+1) + u r (n+2) + r^3*u r (n+3)
  rw [hp] at *
  nlinarith only [huv]

lemma w_lower_limit (r L : ℝ) (hr : 1 < r) (hp : r^3=r^2+1)
    (hl : Tendsto (u r) atTop (𝓝 L)) : w r 13 ≤ (2+r^3)*L := by
  have hl1 : Tendsto (fun n => u r (n+1)) atTop (𝓝 L) :=
    hl.comp (tendsto_add_atTop_nat 1)
  have hl2 : Tendsto (fun n => u r (n+2)) atTop (𝓝 L) :=
    hl.comp (tendsto_add_atTop_nat 2)
  have hw : Tendsto (w r) atTop (𝓝 ((2+r^3)*L)) := by
    have h := (hl.add hl1).add (tendsto_const_nhds.mul hl2 : Tendsto
      (fun n => r^3 * u r (n+2)) atTop (𝓝 (r^3*L)))
    have he : (2+r^3)*L = L+L+r^3*L := by ring
    rw [he]
    exact h
  apply ge_of_tendsto hw
  filter_upwards [eventually_ge_atTop (13:ℕ)] with n hn
  obtain ⟨k, rfl⟩ : ∃ k, n=13+k := ⟨n-13, by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    exact (ih (by omega)).trans (w_mono_step r hr hp _ (by omega))

noncomputable def logApprox (a : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 16, (2 : ℝ) * (1 / (2 * k + 1)) * (a / (a + 2))^(2 * k + 1)

lemma logApprox_le (a : ℝ) (ha : 0 ≤ a) : logApprox a ≤ Real.log (1+a) := by
  have h := Real.hasSum_log_one_add ha
  unfold logApprox
  rw [← h.tsum_eq]
  apply Summable.sum_le_tsum
  · intro k _
    positivity
  · exact h.summable

lemma ll2 : (6931471805/10000000000 : ℝ) ≤ Real.log 2 := by
  have h := logApprox_le 1 (by norm_num)
  have hlo : (6931471805/10000000000 : ℝ) ≤ logApprox 1 := by
    norm_num [logApprox, Finset.sum_range_succ]
  norm_num at h
  exact hlo.trans h

lemma log_cert (k n : ℕ) (a l : ℝ) (ha : 0 ≤ a)
    (hn : (n : ℝ) = 2^k * (1+a))
    (hc : l ≤ k*(6931471805/10000000000 : ℝ)+logApprox a) :
    l ≤ Real.log (n : ℝ) := by
  rw [hn, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  exact hc.trans (add_le_add (mul_le_mul_of_nonneg_left ll2 (by positivity)) (logApprox_le a ha))

lemma ll13 : (803040956/100000000 : ℝ) ≤ Real.log (b 13 : ℝ) := by
  rw [show b 13 = 3073 by decide]
  apply log_cert 11 3073 (1025/2048) _ <;>
    norm_num [logApprox, Finset.sum_range_succ]
lemma ll14 : (1181632093/100000000 : ℝ) ≤ Real.log (b 14 : ℝ) := by
  rw [show b 14 = 135445 by decide]
  apply log_cert 17 135445 (4373/131072) _ <;>
    norm_num [logApprox, Finset.sum_range_succ]
lemma ll15 : (1726745675/100000000 : ℝ) ≤ Real.log (b 15 : ℝ) := by
  rw [show b 15 = 31561758 by decide]
  apply log_cert 24 31561758 (14784542/16777216) _ <;>
    norm_num [logApprox, Finset.sum_range_succ]

private noncomputable abbrev rl : ℝ := 1465571231876768/1000000000000000
private noncomputable abbrev ru : ℝ := 1465571231876769/1000000000000000
private noncomputable abbrev goal : ℝ := 5588265/100000000

lemma rho_bracket (r : ℝ) (hr : 1<r) (hp : r^3=r^2+1) : rl<r ∧ r<ru := by
  have hrp : r^2*(r-1)=1 := by nlinarith
  constructor
  · by_contra! h
    have hm : r^2*(r-1) ≤ rl^2*(rl-1) := by gcongr
    have hh : rl^2*(rl-1)<1 := by norm_num [rl]
    linarith
  · by_contra! h
    have hm : ru^2*(ru-1) ≤ r^2*(r-1) := by
      have hra : 1 ≤ ru := by norm_num [ru]
      gcongr
    have hh : 1<ru^2*(ru-1) := by norm_num [ru]
    linarith

theorem deterministic_lower (r L : ℝ) (hr : 1 < r) (hp : r^3=r^2+1)
    (hl : Tendsto (u r) atTop (𝓝 L)) : goal < L := by
  have h := w_lower_limit r L hr hp hl
  have hb := rho_bracket r hr hp
  have hpos : 0<r := by linarith
  have hp2 : 0<(2+r^3) := by positivity
  have hx : w r 13 = (Real.log (b 13 : ℝ) + Real.log (b 14 : ℝ)/r +
      r*Real.log (b 15 : ℝ))/r^13 := by
    unfold w u
    change Real.log (b 13 : ℝ)/r^13+Real.log (b 14 : ℝ)/r^14+
      r^3*(Real.log (b 15 : ℝ)/r^15) = _
    field_simp
  rw [hx] at h
  have hden : 0<r^13*(2+r^3) := mul_pos (by positivity) hp2
  have hd : r^13*(2+r^3) ≤ ru^13*(2+ru^3) := by
    gcongr
    all_goals exact hb.2.le
  have hm14 : (1181632093/100000000 : ℝ)/ru ≤ Real.log (b 14 : ℝ)/r := by
    have hupper : 0<ru := by norm_num [ru]
    have hlp : 0 ≤ (1181632093/100000000 : ℝ) := by norm_num
    exact (div_le_div_of_nonneg_left hlp hpos hb.2.le).trans
      (div_le_div_of_nonneg_right ll14 hpos.le)
  have hm15 : rl*(1726745675/100000000 : ℝ) ≤ r*Real.log (b 15 : ℝ) := by
    have : 0≤(1726745675/100000000 : ℝ) := by norm_num
    exact (mul_le_mul_of_nonneg_right hb.1.le this).trans (mul_le_mul_of_nonneg_left ll15 hpos.le)
  have hn := add_le_add (add_le_add ll13 hm14) hm15
  have hc : goal * (ru^13*(2+ru^3)) <
      (803040956/100000000 : ℝ)+(1181632093/100000000 : ℝ)/ru+rl*(1726745675/100000000 : ℝ) := by
    norm_num [goal,rl,ru]
  have hg := (mul_le_mul_of_nonneg_left hd (by norm_num [goal])).trans_lt (hc.trans_le hn)
  have hh : Real.log (b 13 : ℝ) + Real.log (b 14 : ℝ)/r +
      r*Real.log (b 15 : ℝ) ≤ L*(r^13*(2+r^3)) := by
    have he : L*(r^13*(2+r^3)) = ((2+r^3)*L)*r^13 := by ring
    rw [he]
    exact (div_le_iff₀ (pow_pos hpos 13)).1 h
  exact (lt_of_mul_lt_mul_right (hg.trans_le hh) hden.le)

end A344388Det

#print axioms A344388Det.deterministic_lower
end


section

open scoped BigOperators
namespace A344388Bellman
variable {ι : Type*} [Fintype ι]

theorem average_le (w : ι → ℝ) (p : ι → ι → ℝ) (h a : ι → ℝ) (C : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i = 1)
    (hs : ∀ j, ∑ i, w i * p i j = w j)
    (ha : ∀ i, a i + (∑ j, p i j * h j) - h i ≤ C) :
    ∑ i, w i * a i ≤ C := by
  have he : ∑ i, w i * (∑ j, p i j * h j) = ∑ j, w j * h j := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hs]
  have hl : (∑ i, w i * (a i + (∑ j, p i j * h j) - h i)) ≤ ∑ i, w i * C :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ha i) (hw i))
  simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hl
  rw [he, ← Finset.sum_mul, hm, one_mul] at hl
  linarith only [hl]

theorem column_le (w : ι → ℝ) (p : ι → ι → ℝ) (h a₀ a₁ : ι → ℝ) (C : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i = 1)
    (hs : ∀ j, ∑ i, w i * p i j = w j)
    (h₀ : ∀ i, a₀ i + (∑ j, p i j * h j) - h i ≤ C)
    (h₁ : ∀ i, a₁ i + (∑ j, p i j * h j) - h i ≤ C) :
    (Real.exp (∑ i, w i * min (a₀ i) (a₁ i)) +
      Real.exp (∑ i, w i * max (a₀ i) (a₁ i))) / 2 ≤ Real.exp C := by
  have hx : ∀ i, max (a₀ i) (a₁ i) + (∑ j, p i j * h j) - h i ≤ C := by
    intro i
    rcases le_total (a₀ i) (a₁ i) with hh | hh
    · simpa [max_eq_right hh] using h₁ i
    · simpa [max_eq_left hh] using h₀ i
  have hmin : ∀ i, min (a₀ i) (a₁ i) + (∑ j, p i j * h j) - h i ≤ C := by
    intro i
    have ht := min_le_left (a₀ i) (a₁ i)
    have hh := h₀ i
    linarith only [ht, hh]
  have er := Real.exp_le_exp.mpr (average_le w p h _ C hw hm hs hx)
  have el := Real.exp_le_exp.mpr (average_le w p h _ C hw hm hs hmin)
  linarith only [er, el]


open Filter
open scoped Topology

/-- Once a uniform eventual bound on entries is established, no convergence
theorem for Gaussian stationary distributions is needed. -/
theorem no_larger_limit (column : ℕ → ℝ) (C L : ℝ) (hCL : C < L)
    (hbound : ∀ᶠ k in atTop, column k ≤ Real.exp C) :
    ¬ Tendsto column atTop (𝓝 (Real.exp L)) := by
  intro h
  have hb : Real.exp L ≤ Real.exp C := le_of_tendsto h hbound
  exact (not_le_of_gt (Real.exp_lt_exp.mpr hCL)) hb

#print axioms column_le
#print axioms no_larger_limit
end A344388Bellman
end


section



noncomputable section
open Real MeasureTheory Set Filter
open scoped Interval

namespace A344388.SmallAngle

def J : Set ℝ := Icc 0 (π / 2)

def Bounded (H : ℝ → ℝ) : Prop := ∀ x ∈ J, |H x| ≤ 1

def Lip (H : ℝ → ℝ) : Prop := ∀ x ∈ J, ∀ y ∈ J, |H x - H y| ≤ 2 * |x - y|

def phi (x : ℝ) : ℝ := exp (-(x ^ 2) / 2) / √(2 * π)
def q (t z : ℝ) : ℝ := phi (z - t) + phi (z + t)
def p (z : ℝ) : ℝ := 2 * phi z
def A (H : ℝ → ℝ) (t z : ℝ) : ℝ := log √(t ^ 2 + z ^ 2) + H (arctan (z / t))
def B (H : ℝ → ℝ) (z : ℝ) : ℝ := log z + H (π / 2)

def D (H : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ z in Ioi (0 : ℝ), q t z * A H t z) - log √(1 + t ^ 2) - H (arctan t)

def D₀ (H : ℝ → ℝ) : ℝ := (∫ z in Ioi (0 : ℝ), p z * B H z) - H 0

def F (H : ℝ → ℝ) (t z : ℝ) : ℝ := q t z * A H t z - p z * B H z

variable {H : ℝ → ℝ} {t z : ℝ}

/-! ### Uniform and exponentially decaying bounds for the two densities -/

private lemma sqrt_two_pi : 2 ≤ √(2 * π) := by
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  linarith [Real.pi_gt_three]

private lemma exp_diff {a b c M : ℝ} (ha : exp a ≤ M) (hb : exp b ≤ M)
    (hc : |a - b| ≤ c) : |exp a - exp b| ≤ c * M := by
  have hc' := (abs_nonneg _).trans hc
  have aux (x y : ℝ) (hx : exp x ≤ M) (h : x - y ≤ c) : exp x - exp y ≤ c * M := by
    have h1 : 1 - exp (y - x) ≤ c := by linarith [add_one_le_exp (y - x)]
    calc
      exp x - exp y = (1 - exp (y - x)) * exp x := by
        rw [sub_mul, one_mul, ← exp_add, sub_add_cancel]
      _ ≤ c * exp x := mul_le_mul_of_nonneg_right h1 (exp_pos _).le
      _ ≤ c * M := mul_le_mul_of_nonneg_left hx hc'
  apply abs_sub_le_iff.mpr
  exact ⟨aux a b ha (le_trans (le_abs_self _) hc),
    aux b a hb (by rw [abs_sub_comm] at hc; exact le_trans (le_abs_self _) hc)⟩

private lemma q_nonneg (t z : ℝ) : 0 ≤ q t z := by unfold q phi; positivity
private lemma p_nonneg (z : ℝ) : 0 ≤ p z := by unfold p phi; positivity

private lemma densities (ht : 0 < t) (ht' : t ≤ 1/4) (hz : 0 < z) {M : ℝ}
    (hM : ∀ u : ℝ, |u| ≤ t → exp (-((z + u) ^ 2) / 2) ≤ M) :
    q t z ≤ M ∧ p z ≤ M ∧ |q t z - p z| ≤ t * (z + 1) * M := by
  have hm := hM (-t) (by rw [abs_neg, abs_of_pos ht])
  rw [← sub_eq_add_neg] at hm
  have hp := hM t (by rw [abs_of_pos ht])
  have ho := hM 0 (by simpa using ht.le)
  rw [add_zero] at ho
  have hpos := lt_of_lt_of_le (exp_pos _) ho
  have hs := sqrt_two_pi
  have hd : 0 < √(2 * π) := by positivity
  have h₁ : |-(z - t) ^ 2 / 2 - -z ^ 2 / 2| ≤ t * (z + 1) := by
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg ht.le hz.le, mul_le_mul_of_nonneg_left ht' ht.le]
  have h₂ : |-(z + t) ^ 2 / 2 - -z ^ 2 / 2| ≤ t * (z + 1) := by
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg ht.le hz.le, mul_le_mul_of_nonneg_left ht' ht.le]
  have h₃ := exp_diff hm ho h₁
  have h₄ := exp_diff hp ho h₂
  unfold q p phi
  rw [← add_div, ← mul_div_assoc]
  refine ⟨(div_le_iff₀ hd).2 ?_, (div_le_iff₀ hd).2 ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hs hpos.le]
  · nlinarith [mul_le_mul_of_nonneg_left hs hpos.le]
  · rw [← sub_div, abs_div, abs_of_pos hd, div_le_iff₀ hd]
    have hx := mul_le_mul_of_nonneg_left hs (show 0 ≤ t * (z + 1) * M by positivity)
    rw [abs_le] at h₃ h₄ ⊢
    constructor <;> linarith

private lemma uniform_density (ht : 0 < t) (ht' : t ≤ 1/4) (hz : 0 < z) :
    q t z ≤ 1 ∧ p z ≤ 1 ∧ |q t z - p z| ≤ t * (z + 1) := by
  have hM (u : ℝ) (_ : |u| ≤ t) : exp (-((z + u) ^ 2) / 2) ≤ 1 :=
    exp_le_one_iff.mpr (by nlinarith [sq_nonneg (z+u)])
  simpa only [mul_one] using densities ht ht' hz hM

private lemma tail_density (ht : 0 < t) (ht' : t ≤ 1/4) (hz : 0 < z) :
    q t z ≤ exp (1-z) ∧ p z ≤ exp (1-z) ∧
    |q t z - p z| ≤ t * (z + 1) * exp (1-z) := by
  apply densities ht ht' hz
  intro u hu
  apply exp_le_exp.mpr
  nlinarith [(abs_le.mp hu).1, sq_nonneg (z+u-1)]

private lemma absorb_square (hz : 0 < z) :
    z^2 * exp (1-z) ≤ 8 * exp ((-1 / 2) * z) := by
  have h : z ≤ 4 * exp (z/4-1) := by linarith [add_one_le_exp (z/4-1)]
  have h' : exp (-1) ≤ 1 / 2 := by
    rw [exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])
  calc
    _ ≤ (4 * exp (z/4-1)) ^ 2 * exp (1-z) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz.le h 2) (exp_pos _).le
    _ = 16 * exp (-1) * exp ((-1 / 2) * z) := by
      rw [mul_pow, sq (exp _), mul_assoc, ← exp_add, ← exp_add,
        mul_assoc, ← exp_add]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le

/-! ### Estimates for the radius and the angle -/

private lemma atan_mem {x : ℝ} (hx : 0 ≤ x) : arctan x ∈ J :=
  ⟨arctan_nonneg.mpr hx, (arctan_lt_pi_div_two _).le⟩

private lemma atan_bound {x : ℝ} (hx : 0 ≤ x) : arctan x ≤ x := by
  simpa only [tan_arctan] using Real.le_tan (arctan_nonneg.mpr hx) (arctan_lt_pi_div_two x)

private lemma radius_bounds (ht : 0 < t) (hz : 0 < z) :
    z ≤ √(t ^ 2 + z ^ 2) ∧ √(t ^ 2 + z ^ 2) ≤ z + t := by
  constructor
  · exact (Real.le_sqrt hz.le (by positivity)).mpr (by nlinarith [sq_nonneg t])
  · exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [mul_pos hz ht]⟩

private lemma log_radius (ht : 0 < t) (hz : 0 < z) :
    |log √(t ^ 2 + z ^ 2) - log z| ≤ t / z := by
  obtain ⟨hl, hu⟩ := radius_bounds ht hz
  rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log hz hl))]
  calc
    _ ≤ log (z + t) - log z :=
      sub_le_sub (log_le_log (lt_of_lt_of_le hz hl) hu) le_rfl
    _ = log ((z + t) / z) := (log_div (by positivity) hz.ne').symm
    _ ≤ (z + t) / z - 1 := log_le_sub_one_of_pos (by positivity)
    _ = t / z := by rw [add_div, div_self hz.ne']; ring

private lemma integrand_change (hL : Lip H) (ht : 0 < t) (hz : 0 < z) :
    |A H t z - B H z| ≤ 3 * (t / z) := by
  have hπ : π / 2 ∈ J := ⟨by positivity, le_rfl⟩
  have ha := hL (arctan (z/t)) (atan_mem (by positivity)) _ hπ
  rw [abs_sub_comm (arctan _), abs_of_nonneg (sub_nonneg.mpr (arctan_lt_pi_div_two _).le),
    ← arctan_inv_of_pos (div_pos hz ht), inv_div] at ha
  unfold A B
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (by linarith [log_radius ht hz, atan_bound (div_pos ht hz).le])

private lemma outer (hL : Lip H) (ht : 0 < t) :
    |log √(1 + t ^ 2)| + |H (arctan t) - H 0| ≤ 3 * t := by
  have ha := hL (arctan t) (atan_mem ht.le) 0 ⟨le_rfl, by positivity⟩
  rw [sub_zero, abs_of_nonneg (arctan_nonneg.mpr ht.le)] at ha
  have hl := log_radius ht one_pos
  rw [one_pow, add_comm, log_one, sub_zero, div_one] at hl
  linarith [atan_bound ht.le]

private lemma base_small (hH : Bounded H) (hz : 0 < z) (hz' : z ≤ 1) :
    |B H z| ≤ 1 - log z := by
  have hu := hH (π/2) ⟨by positivity, le_rfl⟩
  apply (abs_add_le _ _).trans
  rw [abs_of_nonpos (log_nonpos hz.le hz')]
  linarith

private lemma base_large (hH : Bounded H) (hz : 1 < z) :
    |B H z| ≤ z := by
  have hu := hH (π/2) ⟨by positivity, le_rfl⟩
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (log_nonneg hz.le)]
  linarith [log_le_sub_one_of_pos (zero_lt_one.trans hz)]

/-! ### Three pointwise majorants -/

private lemma near_bound (hH : Bounded H) (ht : 0 < t) (ht' : t ≤ 1/4)
    (hz : 0 < z) (hzt : z ≤ t) :
    |F H t z| ≤ 4 * (1 - log z) := by
  have hz' : z ≤ 1 := by linarith
  obtain ⟨hq, hp, _⟩ := uniform_density ht ht' hz
  obtain ⟨hl, hu⟩ := radius_bounds ht hz
  have hlog := log_le_log hz hl
  have hlog' := log_nonpos (Real.sqrt_nonneg (t^2+z^2)) (hu.trans (by linarith))
  have hA : |A H t z| ≤ 1 - log z := by
    unfold A
    apply (abs_add_le _ _).trans
    rw [abs_of_nonpos hlog']
    linarith [hH _ (atan_mem (div_pos hz ht).le)]
  unfold F
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (q_nonneg _ _), abs_of_nonneg (p_nonneg _)]
  have h₁ := mul_le_mul hq hA (abs_nonneg _) zero_le_one
  have h₂ := mul_le_mul hp (base_small hH hz hz') (abs_nonneg _) zero_le_one
  linarith [log_nonpos hz.le hz']

private lemma split_F (H : ℝ → ℝ) (t z : ℝ) :
    |F H t z| ≤ q t z * |A H t z - B H z| + |q t z - p z| * |B H z| := by
  have h : F H t z = q t z * (A H t z - B H z) + (q t z - p z) * B H z := by
    unfold F
    ring
  rw [h]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (q_nonneg _ _)]

private lemma middle_bound (hH : Bounded H) (hL : Lip H) (ht : 0 < t) (ht' : t ≤ 1/4)
    (hz : 0 < z) (hz' : z ≤ 1) :
    |F H t z| ≤ 5 * t * z⁻¹ := by
  obtain ⟨hq, _, hd⟩ := uniform_density ht ht' hz
  have hB : |B H z| ≤ z⁻¹ := by
    have he := log_le_sub_one_of_pos (inv_pos.mpr hz)
    rw [log_inv] at he
    linarith [base_small hH hz hz']
  have hdiff : |q t z - p z| ≤ 2 * t := hd.trans (by nlinarith)
  have h₁ := mul_le_mul hq (integrand_change hL ht hz) (abs_nonneg _) zero_le_one
  have h₂ := mul_le_mul hdiff hB (abs_nonneg _) (by positivity)
  apply (split_F H t z).trans
  rw [div_eq_mul_inv] at h₁
  linarith

private lemma far_bound (hH : Bounded H) (hL : Lip H) (ht : 0 < t) (ht' : t ≤ 1/4)
    (hz : 1 < z) :
    |F H t z| ≤ 40 * t * exp ((-1 / 2) * z) := by
  have hz0 := zero_lt_one.trans hz
  obtain ⟨hq, _, hd⟩ := tail_density ht ht' hz0
  have hA : |A H t z - B H z| ≤ 3 * t :=
    (integrand_change hL ht hz0).trans
      (mul_le_mul_of_nonneg_left (div_le_self ht.le hz.le) (by norm_num))
  have h₁ := mul_le_mul hq hA (abs_nonneg _) (exp_pos _).le
  have h₂ := mul_le_mul hd (base_large hH hz) (abs_nonneg _) (by positivity)
  have h₃ : 3 + (z + 1) * z ≤ 5 * z ^ 2 := by nlinarith
  calc
    _ ≤ _ := split_F H t z
    _ ≤ _ := add_le_add h₁ h₂
    _ = t * ((3 + (z + 1) * z) * exp (1 - z)) := by ring
    _ ≤ t * (5 * z^2 * exp (1-z)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h₃ (exp_pos _).le) ht.le
    _ = (5*t) * (z^2 * exp (1-z)) := by ring
    _ ≤ (5*t) * (8 * exp ((-1 / 2) * z)) :=
      mul_le_mul_of_nonneg_left (absorb_square hz0) (by positivity)
    _ = _ := by ring

/-! ### Integrability and exact majorant integrals -/

private lemma continuous_ref : ContinuousOn (fun z => p z * B H z) (Ioi 0) := by
  have hp : Continuous p := by unfold p phi; fun_prop
  have hl : ContinuousOn log (Ioi 0) := fun x hx =>
    (continuousAt_log (ne_of_gt (show 0 < x from hx))).continuousWithinAt
  exact hp.continuousOn.mul (hl.add continuousOn_const)

private lemma continuous_F (hL : Lip H) (ht : 0 < t) :
    ContinuousOn (F H t) (Ioi 0) := by
  have hH : LipschitzOnWith 2 H J := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa [Real.dist_eq] using hL x hx y hy
  have hq : Continuous (q t) := by unfold q phi; fun_prop
  have hr : Continuous (fun z : ℝ => √(t^2 + z^2)) := by fun_prop
  have hl : Continuous (fun z : ℝ => log √(t^2 + z^2)) :=
    hr.log (fun z => by dsimp; positivity)
  have ha : Continuous (fun z : ℝ => arctan (z / t)) := by fun_prop
  have hm : MapsTo (fun z : ℝ => arctan (z / t)) (Ioi 0) J :=
    fun z hz => atan_mem (div_pos (show 0 < z from hz) ht).le
  exact (hq.continuousOn.mul
    (hl.continuousOn.add (hH.continuousOn.comp ha.continuousOn hm))).sub continuous_ref

private lemma majorize {f g : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hf : ContinuousOn f s) (hg : IntegrableOn g s)
    (h : ∀ x ∈ s, |f x| ≤ g x) :
    IntegrableOn f s ∧ |∫ x in s, f x| ≤ ∫ x in s, g x := by
  have hb : ∀ᵐ x ∂volume.restrict s, ‖f x‖ ≤ g x := by
    filter_upwards [ae_restrict_mem hs] with x hx
    simpa only [Real.norm_eq_abs] using h x hx
  refine ⟨Integrable.mono' hg (hf.aestronglyMeasurable hs) hb, ?_⟩
  simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le hg hb

private lemma near_int (a : ℝ) :
    IntervalIntegrable (fun z => 1 - log z) volume 0 a :=
  intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_log'

private lemma tail_int (c : ℝ) :
    IntegrableOn (fun z => c * exp ((-1 / 2) * z)) (Ioi 1) :=
  Integrable.const_mul (integrableOn_exp_mul_Ioi (a := -1 / 2) (by norm_num) 1) c

theorem reference_integrable (hH : Bounded H) :
    IntegrableOn (fun z => p z * B H z) (Ioi 0) := by
  have hc := continuous_ref (H := H)
  have h₁ : IntegrableOn (fun z => p z * B H z) (Ioc 0 1) := by
    refine (majorize measurableSet_Ioc (hc.mono (fun _ hx => hx.1))
      (near_int 1).1 ?_).1
    intro z hz
    have hp := (uniform_density (t := 1/4) (by norm_num) le_rfl hz.1).2.1
    rw [abs_mul, abs_of_nonneg (p_nonneg z)]
    simpa only [one_mul] using mul_le_mul hp (base_small hH hz.1 hz.2) (abs_nonneg _) zero_le_one
  have h₂ : IntegrableOn (fun z => p z * B H z) (Ioi 1) := by
    refine (majorize measurableSet_Ioi (hc.mono (Ioi_subset_Ioi zero_le_one))
      (tail_int 8) ?_).1
    intro z hz
    have hz1 : 1 < z := hz
    have hz0 := zero_lt_one.trans hz1
    have hp := (tail_density (t := 1/4) (by norm_num) le_rfl hz0).2.1
    rw [abs_mul, abs_of_nonneg (p_nonneg z)]
    have hb : |B H z| ≤ z^2 := (base_large hH hz1).trans (by nlinarith)
    apply (mul_le_mul hp hb (abs_nonneg _) (exp_pos _).le).trans
    rw [mul_comm]
    exact absorb_square hz0
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact h₁.union h₂

private lemma integral_near (ht : 0 < t) :
    (∫ z in Ioc 0 t, 4 * (1 - log z)) = 4 * t * (2 - log t) := by
  rw [← intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_log',
    intervalIntegral.integral_const, integral_log, smul_eq_mul]
  ring

private lemma integral_middle (ht : 0 < t) (ht1 : t ≤ 1) :
    (∫ z in Ioc t 1, 5 * t * z⁻¹) = -(5 * t * log t) := by
  have h0 : (0 : ℝ) ∉ [[t, 1]] := by
    rw [uIcc_of_le ht1]
    exact fun h => ht.not_ge h.1
  rw [← intervalIntegral.integral_of_le ht1, intervalIntegral.integral_const_mul,
    integral_inv h0, one_div, log_inv]
  ring

private lemma integral_tail (ht : 0 < t) :
    (∫ z in Ioi (1 : ℝ), 40 * t * exp ((-1 / 2) * z)) ≤ 80 * t := by
  rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-1 / 2 : ℝ) < 0)]
  have he : exp ((-1 / 2) * 1) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left he ht.le]

private lemma difference_integral (hH : Bounded H) (hL : Lip H)
    (ht : 0 < t) (ht' : t ≤ 1/4) :
    IntegrableOn (F H t) (Ioi 0) ∧
    |∫ z in Ioi (0 : ℝ), F H t z| ≤ t * (88 - 9 * log t) := by
  have hc := continuous_F hL ht
  have ht1 : t ≤ 1 := by linarith
  have hi : ContinuousOn (fun z : ℝ => z⁻¹) (Icc t 1) := by
    exact continuousOn_id.inv₀ (fun z hz => (ht.trans_le hz.1).ne')
  have hi' : IntegrableOn (fun z => 5 * t * z⁻¹) (Ioc t 1) :=
    Integrable.const_mul (hi.integrableOn_Icc.mono_set Ioc_subset_Icc_self) _
  obtain ⟨hn, h₁⟩ := majorize (s := Ioc 0 t) measurableSet_Ioc
    (hc.mono (fun _ hx => hx.1)) ((near_int t).const_mul 4).1
    (fun _ hz => near_bound hH ht ht' hz.1 hz.2)
  obtain ⟨hm, h₂⟩ := majorize (s := Ioc t 1) measurableSet_Ioc
    (hc.mono (fun _ hx => ht.trans hx.1)) hi'
    (fun _ hz => middle_bound hH hL ht ht' (ht.trans hz.1) hz.2)
  obtain ⟨hf, h₃⟩ := majorize (s := Ioi 1) measurableSet_Ioi
    (hc.mono (Ioi_subset_Ioi zero_le_one)) (tail_int (40*t))
    (fun _ hz => far_bound hH hL ht ht' hz)
  rw [integral_near ht] at h₁
  rw [integral_middle ht ht1] at h₂
  have h₄ := h₃.trans (integral_tail ht)
  have hd : Disjoint (Ioc (0 : ℝ) t) (Ioc t 1) :=
    Set.disjoint_left.mpr (fun _ hx hy => hy.1.not_ge hx.2)
  have hd' : Disjoint (Ioc (0 : ℝ) t ∪ Ioc t 1) (Ioi 1) := by
    rw [Ioc_union_Ioc_eq_Ioc ht.le ht1]
    exact Set.disjoint_left.mpr (fun x hx hy => (show 1 < x from hy).not_ge hx.2)
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
      ← Ioc_union_Ioc_eq_Ioc ht.le ht1]
  refine ⟨(hn.union hm).union hf, ?_⟩
  rw [setIntegral_union hd' measurableSet_Ioi (hn.union hm) hf,
      setIntegral_union hd measurableSet_Ioc hn hm]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  linarith

theorem shifted_integrable (hH : Bounded H) (hL : Lip H)
    (ht : 0 < t) (ht' : t ≤ 1/4) :
    IntegrableOn (fun z => q t z * A H t z) (Ioi 0) := by
  have h := (difference_integral hH hL ht ht').1.add (reference_integrable hH)
  simpa only [Pi.add_def, F, sub_add_cancel] using h

/-- Quantitative comparison to the reference integral on the whole interval (0, 1/4]. -/
theorem small_angle_sharp (hH : Bounded H) (hL : Lip H)
    (ht : 0 < t) (ht' : t ≤ 1/4) :
    |D H t - D₀ H| ≤ t * (91 + 9 * |log t|) := by
  have hi := (difference_integral hH hL ht ht').2
  unfold F at hi
  rw [integral_sub (shifted_integrable hH hL ht ht') (reference_integrable hH)] at hi
  have ho := outer hL ht
  have hlog := log_nonpos ht.le (show t ≤ 1 by linarith)
  rw [abs_of_nonpos hlog]
  unfold D D₀
  have h₁ := (abs_le.mp hi)
  have h₂ := le_abs_self (log √(1 + t ^ 2))
  have h₃ := neg_le_abs (log √(1 + t ^ 2))
  have h₄ := le_abs_self (H (arctan t) - H 0)
  have h₅ := neg_le_abs (H (arctan t) - H 0)
  rw [abs_le]
  constructor <;> linarith only [h₁.1, h₁.2, h₂, h₃, h₄, h₅, ho]

theorem small_angle (hH : Bounded H) (hL : Lip H)
    (ht : 0 < t) (ht' : t ≤ 1/4) :
    |D H t - D₀ H| ≤ 100 * t * (1 + |log t|) := by
  apply (small_angle_sharp hH hL ht ht').trans
  nlinarith [mul_nonneg ht.le (abs_nonneg (log t))]

/-! ### Transfer from the node exp (-32), without evaluating D at zero -/

private lemma modulus_mono {a : ℝ} (ht : 0 < t) (hta : t ≤ a) (ha : a ≤ 1) :
    t * (1 + |log t|) ≤ a * (1 + |log a|) := by
  have ha0 := ht.trans_le hta
  have h := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos ha0 ht)) ht.le
  rw [log_div ha0.ne' ht.ne', sub_mul (a / t), div_mul_cancel₀ a ht.ne'] at h
  have hlog := log_nonpos ha0.le ha
  rw [abs_of_nonpos (log_nonpos ht.le (hta.trans ha)), abs_of_nonpos hlog]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hta) hlog]

/-- A comparison between any two positive slopes in the proven range. -/
theorem compare_node (hH : Bounded H) (hL : Lip H) {a : ℝ}
    (ht : 0 < t) (hta : t ≤ a) (ha : a ≤ 1/4) :
    |D H t - D H a| ≤ 200 * a * (1 + |log a|) := by
  have hm := modulus_mono ht hta (by linarith)
  have h₁ := small_angle hH hL ht (hta.trans ha)
  have h₂ := small_angle hH hL (ht.trans_le hta) ha
  apply (abs_sub_le _ (D₀ H) _).trans
  rw [abs_sub_comm (D₀ H)]
  linarith

private lemma cutoff_lt : exp (-32) < 1 / 70000000000000 := by
  have hl : (271 / 100 : ℝ) < exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow := pow_le_pow_left₀ (by norm_num) hl.le 32
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)

theorem compare_exp_neg32 (hH : Bounded H) (hL : Lip H)
    (ht : 0 < t) (ht' : t ≤ exp (-32)) :
    |D H t - D H (exp (-32))| ≤ 6600 * exp (-32) := by
  have h := compare_node hH hL ht ht' (by linarith [cutoff_lt])
  rw [Real.log_exp, abs_of_neg (by norm_num : (-32 : ℝ) < 0)] at h
  linarith

theorem extend_exp_neg32 (hH : Bounded H) (hL : Lip H)
    (ht : 0 < t) (ht' : t ≤ exp (-32)) :
    |D H t - D H (exp (-32))| < 1 / 10000000000 := by
  apply lt_of_le_of_lt (compare_exp_neg32 hH hL ht ht')
  linarith [cutoff_lt]

theorem D_even (he : ∀ x, H (-x) = H x) (t : ℝ) : D H (-t) = D H t := by
  have hq (z : ℝ) : q (-t) z = q t z := by
    unfold q
    rw [sub_neg_eq_add, ← sub_eq_add_neg, add_comm]
  have hA (z : ℝ) : A H (-t) z = A H t z := by
    unfold A
    rw [neg_sq, div_neg, Real.arctan_neg, he]
  simp only [D, hq, hA, neg_sq, Real.arctan_neg, he]

/-- Both signs are covered by the same positive node. Zero is expressly excluded. -/
theorem extend_signed (hH : Bounded H) (hL : Lip H) (he : ∀ x, H (-x) = H x)
    (ht : t ≠ 0) (ht' : |t| ≤ exp (-32)) :
    |D H t - D H (exp (-32))| < 1 / 10000000000 := by
  have h := extend_exp_neg32 hH hL (abs_pos.mpr ht) ht'
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · rwa [abs_of_neg hneg, D_even he] at h
  · rwa [abs_of_pos hpos] at h

/-- Ready to compose with an upper bound at the first positive node. -/
theorem transfer_upper (hH : Bounded H) (hL : Lip H)
    (ht : 0 < t) (ht' : t ≤ exp (-32)) {U : ℝ} (hu : D H (exp (-32)) ≤ U) :
    D H t < U + 1 / 10000000000 := by
  have h := (abs_lt.mp (extend_exp_neg32 hH hL ht ht')).2
  linarith

#print axioms reference_integrable
#print axioms shifted_integrable
#print axioms small_angle_sharp
#print axioms small_angle
#print axioms compare_exp_neg32
#print axioms extend_exp_neg32
#print axioms extend_signed
#print axioms transfer_upper

end A344388.SmallAngle


/-!
# A344388: A recurrence growth constant and a Lyapunov constant

Source: https://oeis.org/A344388
Credit: @saphitv

Wright and Trefethen's Table 1 gives a calculated column on angular meshes of
size `N = 32, 64, 128, ...`. Sections 2.1 and 2.2 specify the transition
probabilities and the two endpoint estimates used for each entry.
See https://people.maths.ox.ac.uk/trefethen/publication/PDF/2001_92.pdf .
-/

namespace OMA.S_oeis_a344388

open Filter
open scoped Topology

theorem b_bridge (n : ℕ) : b n = A344388Det.b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · rfl
    rcases n with _ | n
    · rfl
    rcases n with _ | n
    · rfl
    rw [b, A344388Det.b, ih n (by omega), ih (n+1) (by omega), ih (n+2) (by omega)]

theorem entry_bound_of_residual (N : ℕ) (value C : ℝ) (H : Fin N → ℝ)
    (hv : IsColumnEntry N value)
    (hl : ∀ i : Fin N, amplification N (edge N i.val) +
       (∑ j : Fin N, transition N i j * H j) - H i ≤ C)
    (hr : ∀ i : Fin N, amplification N (edge N (i.val + 1)) +
       (∑ j : Fin N, transition N i j * H j) - H i ≤ C) :
    value ≤ Real.exp C := by
  obtain ⟨w, hw, hm, hs, rfl⟩ := hv
  exact A344388Bellman.column_le w (transition N) H
    (fun i => amplification N (edge N i.val))
    (fun i => amplification N (edge N (i.val + 1))) C hw hm hs hl hr

/-- The unpublished root reduction. The sole remaining hypothesis is a uniform
finite-mesh Gaussian upper bound, to be supplied by analysis and the certificate. -/
theorem disjoint_of_gaussian_upper
    (hcol : ∀ᶠ k : ℕ in atTop, ∀ y : ℝ, IsColumnEntry (2^(k+5)) y →
            y ≤ Real.exp (5588265/100000000)) :
    ¬ (∃ ρ L : ℝ, 1 < ρ ∧ ρ ^ 3 = ρ ^ 2 + 1 ∧
    Tendsto (fun n : ℕ => Real.log (b n : ℝ) / ρ ^ n) atTop (𝓝 L) ∧
    ∃ column : ℕ → ℝ, (∀ k, IsColumnEntry (2 ^ (k + 5)) (column k)) ∧
      Tendsto column atTop (𝓝 (Real.exp L))) := by
  rintro ⟨ρ, L, hr, hp, hd, column, he, ht⟩
  have hd' : Tendsto (A344388Det.u ρ) atTop (𝓝 L) := by
    have hfun : (fun n : ℕ => Real.log (b n : ℝ) / ρ ^ n) = A344388Det.u ρ := by
      funext n
      rw [A344388Det.u, b_bridge]
    exact hfun ▸ hd
  have hs : (5588265/100000000 : ℝ) < L := A344388Det.deterministic_lower ρ L hr hp hd'
  have hsep : (5588265/100000000 : ℝ) < L := hs
  have he' : ∀ᶠ k : ℕ in atTop, column k ≤ Real.exp (5588265/100000000) :=
    hcol.mono fun k hk => hk _ (he k)
  exact A344388Bellman.no_larger_limit column _ L hsep he' ht

#print axioms entry_bound_of_residual
#print axioms disjoint_of_gaussian_upper

theorem slope_ne_zero_of_even (N : ℕ) (hN : Even N) (j : Fin N) :
    slope N j ≠ 0 := by
  have hNp : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hj : (j.val:ℝ) < N := by exact_mod_cast j.isLt
  have hj1 : ((j.val+1:ℕ):ℝ) ≤ N := by exact_mod_cast j.isLt
  have hj0 : (0:ℝ) ≤ j.val := by positivity
  let q : ℝ := (2 * (j.val:ℝ) + 1 - N) / (2 * (N:ℝ))
  have hqlo : -(1/2:ℝ) < q := by
    dsimp [q]
    apply (lt_div_iff₀ (by positivity : 0 < 2 * (N:ℝ))).2
    linarith
  have hqhi : q < 1/2 := by
    dsimp [q]
    apply (div_lt_iff₀ (by positivity : 0 < 2 * (N:ℝ))).2
    push_cast at hj1
    linarith
  have iz : q ≠ 0 := by
    intro hh
    have a : 2 * (j.val:ℝ) + 1 = N := by
      have := (div_eq_zero_iff.mp hh)
      rcases this with h | h
      · linarith
      · exact False.elim ((by positivity : (0:ℝ) < 2 * (N:ℝ)).ne' h)
    have na : 2 * j.val + 1 = N := by exact_mod_cast a
    obtain ⟨s, hs⟩ := hN
    omega
  have ht : (edge N j + edge N (j.val+1))/2 = q * Real.pi := by
    simp only [edge, Nat.cast_add, Nat.cast_one, q]
    field_simp [hNp.ne']
    ring
  rw [slope, ht]
  have hπ := Real.pi_pos
  rcases lt_or_gt_of_ne iz with h | h
  · have hlo : -(Real.pi/2) < q * Real.pi := by
      have hle := mul_lt_mul_of_pos_right hqlo hπ
      linarith
    exact ne_of_lt (Real.tan_neg_of_neg_of_pi_div_two_lt (mul_neg_of_neg_of_pos h hπ) hlo)
  · have hhi : q * Real.pi < Real.pi/2 := by
      have hle := mul_lt_mul_of_pos_right hqhi hπ
      linarith
    exact ne_of_gt (Real.tan_pos_of_pos_of_lt_pi_div_two (mul_pos h hπ) hhi)

#print axioms slope_ne_zero_of_even

theorem unique_arctan_bin (N : ℕ) (hN : 0 < N) (x : ℝ) :
    ∃! j : Fin N, Real.arctan x ∈ Set.Ico (edge N j) (edge N (j.val+1)) := by
  have hp := Real.pi_pos
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  let s := (Real.arctan x / Real.pi + 1/2) * (N:ℝ)
  have he (j : ℕ) : edge N j ≤ Real.arctan x ↔ (j:ℝ) ≤ s := by
    rw [edge, ← le_div_iff₀ hp, sub_le_iff_le_add, div_le_iff₀ hNr]
  have ht (j : ℕ) : Real.arctan x < edge N j ↔ s < (j:ℝ) := by
    rw [edge, ← div_lt_iff₀ hp, lt_sub_iff_add_lt, lt_div_iff₀ hNr]
  have h₀ : 0 ≤ s := by
    have hz : edge N 0 ≤ Real.arctan x := by
      simp only [edge, Nat.cast_zero, zero_div, zero_sub]
      linarith [Real.neg_pi_div_two_lt_arctan x]
    simpa only [Nat.cast_zero] using (he 0).1 hz
  have htop : s < (N:ℝ) := (ht N).1 (by
    rw [edge, div_self hNr.ne']
    linarith [Real.arctan_lt_pi_div_two x])
  have hlt : ⌊s⌋₊ < N := (Nat.floor_lt h₀).2 htop
  let i : Fin N := ⟨⌊s⌋₊, hlt⟩
  have hslo : (i.val:ℝ) ≤ s := Nat.floor_le h₀
  have hshi : s < (i.val:ℝ) + 1 := Nat.lt_floor_add_one s
  refine ⟨i, ⟨(he _).2 hslo, (ht _).2 (by exact_mod_cast hshi)⟩, ?_⟩
  intro j hj
  have h1 := (he j.val).1 hj.1
  have h2 := (ht (j.val+1)).1 hj.2
  apply Fin.ext
  apply le_antisymm
  · exact Nat.le_floor h1
  · have hh : (i.val:ℝ) < (j.val+1:ℕ) := hslo.trans_lt h2
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hh)

#print axioms unique_arctan_bin

open MeasureTheory in
theorem sum_binMass (N : ℕ) (hN : 0 < N) (f : ℝ → ℝ) (hf : Measurable f) :
    ∑ j : Fin N, binMass N j f = 1 := by
  classical
  let μ := ProbabilityTheory.gaussianReal 0 1
  let B (j : Fin N) := {c : ℝ | Real.arctan (f c) ∈ Set.Ico (edge N j) (edge N (j.val+1))}
  have hB (j : Fin N) : MeasurableSet (B j) :=
    (Real.continuous_arctan.measurable.comp hf) measurableSet_Ico
  have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin N))) B := by
    intro i _ j _ hij
    change Disjoint (B i) (B j)
    rw [Set.disjoint_left]
    intro c hi hj
    obtain ⟨k, _, hk⟩ := unique_arctan_bin N hN (f c)
    exact hij ((hk i hi).trans (hk j hj).symm)
  have hu : (⋃ j ∈ (Finset.univ : Finset (Fin N)), B j) = Set.univ := by
    ext c
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨j, hj, _⟩ := unique_arctan_bin N hN (f c)
    exact ⟨j, hj⟩
  have hμ : μ Set.univ = ∑ j : Fin N, μ (B j) := by
    rw [← hu]
    exact measure_biUnion_finset hd (fun j _ => hB j)
  change ∑ j : Fin N, (μ (B j)).toReal = 1
  rw [← ENNReal.toReal_sum (fun j _ => measure_ne_top μ (B j)), ← hμ]
  simp

#print axioms sum_binMass

open MeasureTheory in
theorem integral_binned (N : ℕ) (f : ℝ → ℝ) (hf : Measurable f) (g : Fin N → ℝ) :
    (∫ c : ℝ, ∑ j : Fin N,
      {z : ℝ | Real.arctan (f z) ∈ Set.Ico (edge N j) (edge N (j.val+1))}.indicator
        (fun _ => g j) c ∂(ProbabilityTheory.gaussianReal 0 1)) =
    ∑ j : Fin N, binMass N j f * g j := by
  classical
  let μ := ProbabilityTheory.gaussianReal 0 1
  let B (j : Fin N) := {c : ℝ | Real.arctan (f c) ∈ Set.Ico (edge N j) (edge N (j.val+1))}
  have hB (j : Fin N) : MeasurableSet (B j) :=
    (Real.continuous_arctan.measurable.comp hf) measurableSet_Ico
  change (∫ c, ∑ j : Fin N, (B j).indicator (fun _ => g j) c ∂μ) =
    ∑ j : Fin N, (μ (B j)).toReal * g j
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [integral_indicator_const (g j) (hB j)]
    rfl
  · intro j _
    exact (integrable_indicator_iff (hB j)).2 (integrableOn_const (measure_ne_top μ (B j)))

#print axioms integral_binned

theorem angle_round_error (N : ℕ) (hN : 0 < N) (j : Fin N) (θ : ℝ)
    (hj : θ ∈ Set.Ico (edge N j) (edge N (j.val+1))) :
    |(edge N j + edge N (j.val+1))/2 - θ| ≤ Real.pi / (2 * (N:ℝ)) := by
  have hNp : (0:ℝ) < N := by exact_mod_cast hN
  have hw : edge N (j.val+1) - edge N j = Real.pi / (N:ℝ) := by
    simp only [edge, Nat.cast_add, Nat.cast_one]
    field_simp [hNp.ne']
    ring
  have h2 : Real.pi / (2 * (N:ℝ)) = (edge N (j.val+1) - edge N j) / 2 := by
    rw [hw]
    ring
  rw [h2, abs_le]
  exact ⟨by linarith [hj.2], by linarith [hj.1]⟩

#print axioms angle_round_error

/-- Suffices to bound both endpoint residuals for all sufficiently fine meshes.
A positive margin is retained for the quadrature-to-integral error. -/
theorem disjoint_of_eventual_residual (C : ℝ) (hC : C < 5588265/100000000)
    (happrox : ∀ ε > 0, ∀ᶠ k : ℕ in atTop,
      ∃ H : Fin (2^(k+5)) → ℝ, let N := 2^(k+5)
        (∀ i : Fin N, amplification N (edge N i.val) +
          (∑ j : Fin N, transition N i j * H j) - H i ≤ C + ε) ∧
        (∀ i : Fin N, amplification N (edge N (i.val+1)) +
          (∑ j : Fin N, transition N i j * H j) - H i ≤ C + ε)) :
    ¬ (∃ ρ L : ℝ, 1 < ρ ∧ ρ ^ 3 = ρ ^ 2 + 1 ∧
    Tendsto (fun n : ℕ => Real.log (b n : ℝ) / ρ ^ n) atTop (𝓝 L) ∧
    ∃ column : ℕ → ℝ, (∀ k, IsColumnEntry (2 ^ (k + 5)) (column k)) ∧
      Tendsto column atTop (𝓝 (Real.exp L))) := by
  apply disjoint_of_gaussian_upper
  let δ := (5588265/100000000 : ℝ) - C
  have hδ : 0 < δ := sub_pos.mpr hC
  filter_upwards [happrox δ hδ] with k hk
  obtain ⟨H, h₀, h₁⟩ := hk
  intro y hy
  have he : C + δ = (5588265/100000000 : ℝ) := by dsimp [δ]; ring
  rw [← he]
  exact entry_bound_of_residual _ _ _ H hy h₀ h₁

#print axioms disjoint_of_eventual_residual

theorem transition_nonnegative (N : ℕ) (i j : Fin N) : 0 ≤ transition N i j := by
  exact ENNReal.toReal_nonneg

theorem transition_sum (N : ℕ) (i : Fin N) : ∑ j : Fin N, transition N i j = 1 := by
  have hf : Measurable (fun c : ℝ => 1 + c / slope N i) := by
    fun_prop
  exact sum_binMass N (Nat.zero_lt_of_lt i.isLt) _ hf

#print axioms transition_sum

noncomputable def selectedBin (N : ℕ) (hN : 0 < N) (x : ℝ) : Fin N :=
  (unique_arctan_bin N hN x).choose

theorem mem_selectedBin (N : ℕ) (hN : 0 < N) (x : ℝ) :
    Real.arctan x ∈ Set.Ico (edge N (selectedBin N hN x))
      (edge N ((selectedBin N hN x).val + 1)) :=
  (unique_arctan_bin N hN x).choose_spec.1

theorem mem_bin_iff_eq_selected (N : ℕ) (hN : 0 < N) (x : ℝ) (j : Fin N) :
    Real.arctan x ∈ Set.Ico (edge N j) (edge N (j.val+1)) ↔ j = selectedBin N hN x := by
  constructor
  · exact (unique_arctan_bin N hN x).choose_spec.2 j
  · rintro rfl
    exact mem_selectedBin N hN x

open MeasureTheory in
theorem integral_of_selectedBin (N : ℕ) (hN : 0 < N)
    (f : ℝ → ℝ) (hf : Measurable f) (g : Fin N → ℝ) :
    (∫ c : ℝ, g (selectedBin N hN (f c)) ∂(ProbabilityTheory.gaussianReal 0 1)) =
      ∑ j : Fin N, binMass N j f * g j := by
  classical
  have he : (fun c : ℝ => g (selectedBin N hN (f c))) =
      (fun c : ℝ => ∑ j : Fin N,
        {z : ℝ | Real.arctan (f z) ∈ Set.Ico (edge N j) (edge N (j.val+1))}.indicator
          (fun _ => g j) c) := by
    funext c
    symm
    calc
      _ = {z : ℝ | Real.arctan (f z) ∈ Set.Ico (edge N (selectedBin N hN (f c)))
          (edge N ((selectedBin N hN (f c)).val+1))}.indicator
          (fun _ => g (selectedBin N hN (f c))) c := by
        refine Finset.sum_eq_single (selectedBin N hN (f c)) ?_ ?_
        · intro i _ hi
          have hn : ¬ Real.arctan (f c) ∈ Set.Ico (edge N i) (edge N (i.val+1)) :=
            fun h => hi ((mem_bin_iff_eq_selected N hN (f c) i).1 h)
          simp only [Set.indicator, Set.mem_ofPred_eq, if_neg hn]
        · simp
      _ = _ := by simp only [Set.indicator, Set.mem_ofPred_eq, if_pos (mem_selectedBin N hN (f c))]
  rw [he]
  exact integral_binned N f hf g

#print axioms integral_of_selectedBin

/-- Pointwise norm estimate when the coefficient of the second coordinate
changes by a positive factor. Written without any singular-value machinery. -/
theorem rescale_norm_sq_le (r y z : ℝ) :
    y^2 + ((r * z + (1-r)*y))^2 ≤ (1+2* |r-1|)^2 * (y^2+z^2) := by
  let d := r-1
  have hh : r*z+(1-r)*y = z + d*(z-y) := by dsimp [d]; ring
  have hz : |z*(z-y)| ≤ 2*(y^2+z^2) := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (z-y), sq_nonneg (z+y), sq_nonneg y, sq_nonneg z]
  have ht : 2*d*z*(z-y) ≤ 4* |d| *(y^2+z^2) := by
    calc
      _ ≤ |2*d*z*(z-y)| := le_abs_self _
      _ = 2* |d| * |z*(z-y)| := by
        rw [show 2*d*z*(z-y) = (2*d)*(z*(z-y)) by ring, abs_mul, abs_mul (2:ℝ) d]
        norm_num
      _ ≤ (2 * |d|) * (2 * (y^2+z^2)) := mul_le_mul_of_nonneg_left hz (by positivity)
      _ = _ := by ring
  have hs : d^2*(z-y)^2 ≤ 4*d^2*(y^2+z^2) := by
    have h₀ : (z-y)^2 ≤ 4*(y^2+z^2) := by
      nlinarith [sq_nonneg (z+y), sq_nonneg y, sq_nonneg z]
    calc
      _ ≤ d^2*(4*(y^2+z^2)) := mul_le_mul_of_nonneg_left h₀ (sq_nonneg d)
      _ = _ := by ring
  rw [hh]
  change y^2+(z+d*(z-y))^2 ≤ (1+2* |d|)^2*(y^2+z^2)
  calc
    _ = y^2+z^2+(2*d*z*(z-y)) + d^2*(z-y)^2 := by ring
    _ ≤ y^2+z^2+4* |d| *(y^2+z^2) + 4*d^2*(y^2+z^2) := by linarith only [ht, hs]
    _ = _ := by rw [← sq_abs d]; ring

#print axioms rescale_norm_sq_le

theorem rescale_norm_sq_pow (r q y z : ℝ) (_hq : 1 ≤ q) (hd : |r-1| ≤ q-1) :
    y^2 + (r*z+(1-r)*y)^2 ≤ q^4 * (y^2+z^2) := by
  have hb : 0 ≤ 1+2* |r-1| := by positivity
  have hc : 1+2* |r-1| ≤ q^2 := by
    nlinarith [sq_nonneg (q-1)]
  have hsq : (1+2* |r-1|)^2 ≤ q^4 := by
    calc
      _ ≤ (q^2)^2 := pow_le_pow_left₀ hb hc _
      _ = _ := by ring
  exact (rescale_norm_sq_le r y z).trans (mul_le_mul_of_nonneg_right hsq (by positivity))

theorem rescale_both_sides (r y z : ℝ) (hr : 0 < r) :
    let q := max r r⁻¹
    y^2 + (r*z+(1-r)*y)^2 ≤ q^4 * (y^2+z^2) ∧
    y^2 + z^2 ≤ q^4 * (y^2 + (r*z+(1-r)*y)^2) := by
  dsimp
  have hinv : 0 < r⁻¹ := inv_pos.mpr hr
  have hbig (s : ℝ) (hs : 0 < s) : 1 ≤ max s s⁻¹ := by
    rcases le_total 1 s with h | h
    · exact h.trans (le_max_left _ _)
    · exact (one_le_inv₀ hs).2 h |>.trans (le_max_right _ _)
  have hdiff (s : ℝ) (hs : 0 < s) : |s-1| ≤ max s s⁻¹ - 1 := by
    rcases le_total 1 s with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact sub_le_sub_right (le_max_left _ _) _
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      have hh : 2-s ≤ s⁻¹ := by
        rw [← one_div]
        exact (le_div_iff₀ hs).2 (by nlinarith [sq_nonneg (s-1)])
      linarith [hh.trans (le_max_right s s⁻¹)]
  have hz : r⁻¹*(r*z+(1-r)*y)+(1-r⁻¹)*y = z := by
    field_simp [hr.ne']
    ring
  constructor
  · exact rescale_norm_sq_pow _ _ _ _ (hbig r hr) (hdiff r hr)
  · have h := rescale_norm_sq_pow (r⁻¹) (max r⁻¹ (r⁻¹)⁻¹) y
      (r*z+(1-r)*y) (hbig _ hinv) (hdiff _ hinv)
    simpa only [hz, inv_inv, max_comm r⁻¹ r] using h

#print axioms rescale_both_sides

theorem log_norm_rescale (r y z : ℝ) (hr : 0 < r) (hpos : 0 < y^2+z^2) :
    |Real.log (Real.sqrt (y^2+(r*z+(1-r)*y)^2)) -
      Real.log (Real.sqrt (y^2+z^2))| ≤ 2* |Real.log r| := by
  let A := y^2+z^2
  let B := y^2+(r*z+(1-r)*y)^2
  let q := max r r⁻¹
  have hA : 0 < A := hpos
  have hq : 0 < q := hr.trans_le (le_max_left _ _)
  obtain ⟨h₀, h₁⟩ : B ≤ q^4*A ∧ A ≤ q^4*B := rescale_both_sides r y z hr
  have hB : 0 < B := pos_of_mul_pos_right (hA.trans_le h₁) (show 0 ≤ q^4 by positivity)
  have hlog : Real.log q = |Real.log r| := by
    rcases le_total r 1 with h | h
    · have hinv := (one_le_inv₀ hr).2 h
      rw [show q = r⁻¹ from max_eq_right (h.trans hinv), Real.log_inv,
        abs_of_nonpos (Real.log_nonpos hr.le h)]
    · have hinv : r⁻¹ ≤ 1 := (inv_le_one₀ hr).2 h
      rw [show q = r from max_eq_left (hinv.trans h), abs_of_nonneg (Real.log_nonneg h)]
  have l₀ := Real.log_le_log hB h₀
  have l₁ := Real.log_le_log hA h₁
  rw [Real.log_mul (pow_pos hq 4).ne' hA.ne', Real.log_pow, hlog] at l₀
  rw [Real.log_mul (pow_pos hq 4).ne' hB.ne', Real.log_pow, hlog] at l₁
  change |Real.log (Real.sqrt B) - Real.log (Real.sqrt A)| ≤ _
  rw [Real.log_sqrt hB.le, Real.log_sqrt hA.le, abs_le]
  norm_num at l₀ l₁
  constructor <;> linarith only [l₀,l₁]

#print axioms log_norm_rescale

noncomputable def logAmp (c θ : ℝ) : ℝ :=
  Real.log (Real.sqrt (Real.sin θ^2+(c*Real.cos θ+Real.sin θ)^2))

/-- For fixed equal-sign nonzero coefficients, amplification difference is
uniformly bounded over the entire projective angular coordinate. -/
theorem logAmp_log_ratio (c c' θ : ℝ) (hc : c ≠ 0) (hr : 0 < c'/c) :
    |logAmp c' θ - logAmp c θ| ≤ 2 * |Real.log (c'/c)| := by
  let y := Real.sin θ
  let x := Real.cos θ
  let z := c*x+y
  have hsum : y^2 + x^2 = 1 := Real.sin_sq_add_cos_sq θ
  have hp : 0 < y^2+z^2 := by
    by_cases hy : y = 0
    · have hx : x ≠ 0 := by
        intro hn
        rw [hy, hn] at hsum
        norm_num at hsum
      have hz : z ≠ 0 := by simpa [z, hy] using mul_ne_zero hc hx
      exact add_pos_of_nonneg_of_pos (sq_nonneg y) (sq_pos_of_ne_zero hz)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hy) (sq_nonneg z)
  have hz : (c'/c)*z + (1-c'/c)*y = c'*x+y := by
    dsimp [z]
    field_simp [hc]
    ring
  have hh := log_norm_rescale (c'/c) y z hr hp
  rw [hz] at hh
  exact hh

#print axioms logAmp_log_ratio

theorem edge_mono (N : ℕ) (hN : 0 < N) : Monotone (edge N) := by
  intro i j hij
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hij' : (i:ℝ) ≤ j := by exact_mod_cast hij
  exact mul_le_mul_of_nonneg_right (sub_le_sub_right
    (div_le_div_of_nonneg_right hij' hNr.le) _) Real.pi_pos.le

theorem midpoint_lower_upper_pos (N : ℕ) (hN : 0 < N) (hE : Even N)
    (c : ℝ) (hc : 0 ≤ c) :
    let j := selectedBin N hN c
    let t := Real.arctan c
    let m := (edge N j + edge N (j.val+1))/2
    t/2 < m ∧ m ≤ (t+Real.pi/2)/2 := by
  dsimp only
  let j := selectedBin N hN c
  let t := Real.arctan c
  have ht : 0 ≤ t := by
    dsimp [t]
    rw [← Real.arctan_zero]
    exact Real.arctan_mono hc
  obtain ⟨k,hk⟩ := hE
  have he0 : edge N k = 0 := by
    have hr : (N:ℝ) = 2*(k:ℝ) := by exact_mod_cast (show N = 2*k by omega)
    have hn : (0:ℝ) < N := by exact_mod_cast hN
    have hq : (k:ℝ)/(N:ℝ) = 1/2 := (div_eq_iff hn.ne').2 (by linarith)
    simp [edge,hq]
  have hj := mem_selectedBin N hN c
  have hjk : k ≤ j.val := by
    by_contra! hlt
    have hh := edge_mono N hN (show j.val+1 ≤ k by omega)
    rw [he0] at hh
    exact (not_le_of_gt (show t < edge N (j.val+1) from hj.2)) (hh.trans ht)
  have h₀ : 0 ≤ edge N j := he0 ▸ edge_mono N hN hjk
  have heN : edge N N = Real.pi / 2 := by
    have hNr : (0:ℝ) < N := by exact_mod_cast hN
    rw [edge,div_self hNr.ne']
    ring
  have h₁ : edge N (j.val+1) ≤ Real.pi/2 :=
    heN ▸ edge_mono N hN (show j.val+1 ≤ N from j.isLt)
  have hl := hj.1
  have hu := hj.2
  change t/2 < (edge N j+edge N (j.val+1))/2 ∧
    (edge N j+edge N (j.val+1))/2 ≤ (t+Real.pi/2)/2
  constructor <;> linarith only [h₀,h₁,hl,hu]

#print axioms midpoint_lower_upper_pos

theorem midpoint_lower_upper_neg (N : ℕ) (hN : 0 < N) (hE : Even N)
    (c : ℝ) (hc : c < 0) :
    let j := selectedBin N hN c
    let t := Real.arctan c
    let m := (edge N j + edge N (j.val+1))/2
    (t-Real.pi/2)/2 ≤ m ∧ m ≤ t/2 := by
  dsimp only
  let j := selectedBin N hN c
  let t := Real.arctan c
  have ht : t < 0 := by
    dsimp [t]
    rw [← Real.arctan_zero]
    exact Real.arctan_strictMono hc
  obtain ⟨k,hk⟩ := hE
  have he0 : edge N k = 0 := by
    have hr : (N:ℝ) = 2*(k:ℝ) := by exact_mod_cast (show N = 2*k by omega)
    have hn : (0:ℝ) < N := by exact_mod_cast hN
    have hq : (k:ℝ)/(N:ℝ) = 1/2 := (div_eq_iff hn.ne').2 (by linarith)
    simp [edge,hq]
  have hj := mem_selectedBin N hN c
  have hjk : j.val < k := by
    by_contra! hlt
    have hh := edge_mono N hN hlt
    rw [he0] at hh
    exact (not_le_of_gt ht) (hh.trans hj.1)
  have h₁ : edge N (j.val+1) ≤ 0 := he0 ▸ edge_mono N hN (show j.val+1 ≤ k by omega)
  have heZ : edge N 0 = -(Real.pi / 2) := by simp [edge]; ring
  have h₀ : -(Real.pi/2) ≤ edge N j := heZ ▸ edge_mono N hN (Nat.zero_le j.val)
  have hl := hj.1
  have hu := hj.2
  change (t-Real.pi/2)/2 ≤ (edge N j+edge N (j.val+1))/2 ∧
    (edge N j+edge N (j.val+1))/2 ≤ t/2
  constructor <;> linarith only [h₀,h₁,hl,hu]

#print axioms midpoint_lower_upper_neg

theorem selected_slope_ratio_pos (N : ℕ) (hN : 0 < N) (hE : Even N)
    (c : ℝ) (hc : c ≠ 0) :
    0 < slope N (selectedBin N hN c) / c := by
  let j := selectedBin N hN c
  let m := (edge N j+edge N (j.val+1))/2
  let θ := Real.arctan c
  change 0 < Real.tan m / c
  rcases lt_or_gt_of_ne hc with hn | hp
  · obtain ⟨hm₀,hm₁⟩ : (θ-Real.pi/2)/2 ≤ m ∧ m ≤ θ/2 :=
      midpoint_lower_upper_neg N hN hE c hn
    have hθ : θ < 0 := by
      dsimp [θ]
      rw [← Real.arctan_zero]
      exact Real.arctan_strictMono hn
    have hθlo : -(Real.pi/2) < θ := Real.neg_pi_div_two_lt_arctan c
    exact div_pos_of_neg_of_neg
      (Real.tan_neg_of_neg_of_pi_div_two_lt (by linarith) (by linarith)) hn
  · obtain ⟨hm₀,hm₁⟩ : θ/2 < m ∧ m ≤ (θ+Real.pi/2)/2 :=
      midpoint_lower_upper_pos N hN hE c hp.le
    have hθ : 0 < θ := by
      dsimp [θ]
      rw [← Real.arctan_zero]
      exact Real.arctan_strictMono hp
    have hθhi : θ < Real.pi/2 := Real.arctan_lt_pi_div_two c
    exact div_pos (Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)) hp

theorem logAmp_selected_ratio (N : ℕ) (hN : 0 < N) (hE : Even N)
    (c θ : ℝ) (hc : c ≠ 0) :
    |logAmp (slope N (selectedBin N hN c)) θ - logAmp c θ| ≤
      2 * |Real.log (slope N (selectedBin N hN c) / c)| :=
  logAmp_log_ratio c _ θ hc (selected_slope_ratio_pos N hN hE c hc)

#print axioms logAmp_selected_ratio

private theorem mesh_pos (k : ℕ) : 0 < (2:ℕ)^(k+5) := by positivity

noncomputable def meshAngle (k : ℕ) (c : ℝ) : ℝ :=
  let N := 2^(k+5)
  let j := selectedBin N (mesh_pos k) c
  (edge N j+edge N (j.val+1))/2

noncomputable def meshCoefficient (k : ℕ) (c : ℝ) : ℝ := Real.tan (meshAngle k c)

theorem mesh_angle_converges (c : ℝ) :
    Tendsto (fun k => meshAngle k c) atTop (𝓝 (Real.arctan c)) := by
  have hp := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)
  have hd : Tendsto (fun k : ℕ => 2*((2^(k+5):ℕ):ℝ)) atTop atTop := by
    have hh := Tendsto.const_mul_atTop (show (0:ℝ)<64 by norm_num) hp
    convert hh using 1
    funext k
    push_cast
    rw [pow_add]
    ring
  have hlim : Tendsto (fun k : ℕ => Real.pi/(2*((2^(k+5):ℕ):ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hd
  apply tendsto_iff_dist_tendsto_zero.2
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hlim
  rw [Real.dist_eq]
  exact angle_round_error _ (mesh_pos k) _ _ (mem_selectedBin _ (mesh_pos k) c)

theorem mesh_coefficient_converges (c : ℝ) :
    Tendsto (fun k => meshCoefficient k c) atTop (𝓝 c) := by
  have h := ((Real.continuousAt_tan).2 (Real.cos_arctan_pos c).ne').tendsto.comp
    (mesh_angle_converges c)
  simpa [meshCoefficient, Real.tan_arctan, Function.comp_def] using h

#print axioms mesh_coefficient_converges

theorem mesh_log_ratio_converges (c : ℝ) (hc : c ≠ 0) :
    Tendsto (fun k => 2 * |Real.log (meshCoefficient k c / c)|) atTop (𝓝 0) := by
  have hdiv := (mesh_coefficient_converges c).div_const c
  rw [div_self hc] at hdiv
  have hl := (Real.continuousAt_log (by norm_num : (1:ℝ) ≠ 0)).tendsto.comp hdiv
  have ha := hl.abs.const_mul (2:ℝ)
  simpa [Function.comp_def] using ha

theorem mesh_logAmp_uniform_bound (k : ℕ) (c θ : ℝ) (hc : c ≠ 0) :
    |logAmp (meshCoefficient k c) θ - logAmp c θ| ≤
      2 * |Real.log (meshCoefficient k c / c)| := by
  have he : Even ((2:ℕ)^(k+5)) := by
    rw [show k+5 = k+4+1 by omega, pow_succ]
    exact even_two.mul_left _
  exact logAmp_selected_ratio _ (mesh_pos k) he c θ hc

theorem mesh_logAmp_converges (c θ : ℝ) (hc : c ≠ 0) :
    Tendsto (fun k => logAmp (meshCoefficient k c) θ) atTop (𝓝 (logAmp c θ)) := by
  apply tendsto_iff_dist_tendsto_zero.2
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) (mesh_log_ratio_converges c hc)
  rw [Real.dist_eq]
  exact mesh_logAmp_uniform_bound k c θ hc

#print axioms mesh_logAmp_converges

private theorem sin_le_two_sin_half_of_le {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x/2 ≤ y) (hy : y ≤ Real.pi/2) : Real.sin x ≤ 2 * Real.sin y := by
  have hs : 0 ≤ Real.sin (x/2) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith) (by linarith [Real.pi_pos])
  calc
    Real.sin x = 2 * Real.sin (x/2) * Real.cos (x/2) := by
      conv_lhs => rw [show x = 2 * (x/2) by ring, Real.sin_two_mul]
    _ ≤ 2 * Real.sin (x/2) := mul_le_of_le_one_right (by positivity) (Real.cos_le_one _)
    _ ≤ 2 * Real.sin y := by
      gcongr
      exact Real.monotoneOn_sin ⟨by linarith [Real.pi_pos],hxy.trans hy⟩
        ⟨by linarith [Real.pi_pos],hy⟩ hxy

private theorem tan_bounds_of_midpoint_pos (c m : ℝ) (hc : 0 < c)
    (hl : Real.arctan c / 2 ≤ m) (hu : m ≤ (Real.arctan c+Real.pi/2)/2) :
    c / (2*Real.sqrt (1+c^2)) ≤ Real.tan m ∧
    Real.tan m ≤ 2*Real.sqrt (1+c^2) := by
  have ht : 0 < Real.arctan c := by simpa using Real.arctan_strictMono hc
  have hT := Real.arctan_lt_pi_div_two c
  have hm : 0 < m := by linarith
  have hM : m < Real.pi/2 := by linarith
  have hcos : 0 < Real.cos m := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hM⟩
  have hS : 0 ≤ Real.sin m := Real.sin_nonneg_of_nonneg_of_le_pi hm.le
    (by linarith [Real.pi_pos])
  have hB : 0 < Real.sqrt (1+c^2) := Real.sqrt_pos.2 (by positivity)
  have hsin : Real.sin (Real.arctan c) ≤ 2*Real.sin m :=
    sin_le_two_sin_half_of_le ht.le hl hM.le
  have hcos' : Real.cos (Real.arctan c) ≤ 2*Real.cos m := by
    have h := sin_le_two_sin_half_of_le (x := Real.pi/2-Real.arctan c)
      (y := Real.pi/2-m) (by linarith) (by linarith) (by linarith)
    simpa only [Real.sin_pi_div_two_sub] using h
  rw [Real.sin_arctan] at hsin
  rw [Real.cos_arctan] at hcos'
  constructor
  · have hle : c / (2*Real.sqrt (1+c^2)) ≤ Real.sin m := by
      rw [div_le_iff₀ (by positivity : 0 < 2*Real.sqrt (1+c^2))]
      rw [div_le_iff₀ hB] at hsin
      convert hsin using 1 <;> ring
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hcos]
    exact (mul_le_of_le_one_right (by positivity) (Real.cos_le_one _)).trans hle
  · rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hcos]
    rw [div_le_iff₀ hB] at hcos'
    exact (Real.sin_le_one _).trans (by nlinarith only [hcos'])

theorem mesh_tan_absolute_bounds (k : ℕ) (c : ℝ) (hc : c ≠ 0) :
    |c| / (2*Real.sqrt (1+c^2)) ≤ |meshCoefficient k c| ∧
    |meshCoefficient k c| ≤ 2*Real.sqrt (1+c^2) := by
  let N : ℕ := 2^(k+5)
  have hE : Even N := by
    dsimp [N]
    rw [show k+5 = k+4+1 by omega,pow_succ]
    exact even_two.mul_left _
  rcases lt_or_gt_of_ne hc with hn | hp
  · have h := midpoint_lower_upper_neg N (mesh_pos k) hE c hn
    change (Real.arctan c-Real.pi/2)/2 ≤ meshAngle k c ∧
      meshAngle k c ≤ Real.arctan c/2 at h
    have hh := tan_bounds_of_midpoint_pos (-c) (-meshAngle k c) (by linarith)
      (by rw [Real.arctan_neg]; linarith [h.2])
      (by rw [Real.arctan_neg]; linarith [h.1])
    have hm : meshAngle k c < 0 := by
      have ht : Real.arctan c < 0 := by simpa using Real.arctan_strictMono hn
      linarith [h.2]
    have hM : -(Real.pi/2) < meshAngle k c := by
      linarith [h.1, Real.neg_pi_div_two_lt_arctan c]
    simpa only [abs_of_neg hn, meshCoefficient, abs_of_neg
      (Real.tan_neg_of_neg_of_pi_div_two_lt hm hM), Real.tan_neg, neg_sq] using hh
  · have h := midpoint_lower_upper_pos N (mesh_pos k) hE c hp.le
    change Real.arctan c/2 < meshAngle k c ∧
      meshAngle k c ≤ (Real.arctan c+Real.pi/2)/2 at h
    have hm : 0 < meshAngle k c := by
      have ht : 0 < Real.arctan c := by simpa using Real.arctan_strictMono hp
      linarith [h.1]
    have hM : meshAngle k c < Real.pi/2 := by
      linarith [h.2, Real.arctan_lt_pi_div_two c]
    simpa only [abs_of_pos hp, meshCoefficient,
      abs_of_pos (Real.tan_pos_of_pos_of_lt_pi_div_two hm hM)] using
        tan_bounds_of_midpoint_pos c (meshAngle k c) hp h.1.le h.2

#print axioms mesh_tan_absolute_bounds

theorem mesh_log_ratio_dominated (k : ℕ) (c : ℝ) (hc : c ≠ 0) :
    2 * |Real.log (meshCoefficient k c / c)| ≤
      2 * (2 + 2 * |c| + |Real.log c|) := by
  let B := 2*Real.sqrt (1+c^2)
  have hp : 0 < |c| := abs_pos.2 hc
  have hb : 0 < B := by dsimp [B]; positivity
  have h := mesh_tan_absolute_bounds k c hc
  change |c| / B ≤ |meshCoefficient k c| ∧ |meshCoefficient k c| ≤ B at h
  have hR : 0 < |meshCoefficient k c| / |c| :=
    div_pos ((div_pos hp hb).trans_le h.1) hp
  have hL : 1 / B ≤ |meshCoefficient k c| / |c| := by
    rw [le_div_iff₀ hp]
    simpa only [div_mul_eq_mul_div, one_mul] using h.1
  have hU : |meshCoefficient k c| / |c| ≤ B / |c| :=
    div_le_div_of_nonneg_right h.2 hp.le
  have hlogL := Real.log_le_log (div_pos (by norm_num) hb) hL
  have hlogU := Real.log_le_log hR hU
  rw [Real.log_div one_ne_zero hb.ne', Real.log_one, zero_sub] at hlogL
  rw [Real.log_div hb.ne' hp.ne', Real.log_abs] at hlogU
  rw [← Real.log_abs (meshCoefficient k c / c), abs_div]
  have hBu : B ≤ 2*(1+|c|) := by
    dsimp [B]
    gcongr
    have hs : (0:ℝ) ≤ |c| := abs_nonneg c
    have hsq := sq_abs c
    nlinarith [Real.sq_sqrt (show 0 ≤ 1+c^2 by positivity),
      Real.sqrt_nonneg (1+c^2),
      mul_nonneg (sub_nonneg.mpr (show (0:ℝ) ≤ 1+|c| by positivity))
        (Real.sqrt_nonneg (1+c^2))]
  have hbLog : Real.log B ≤ 2+2*|c| := (Real.log_le_sub_one_of_pos hb).trans (by linarith)
  have h₁ := le_abs_self (Real.log c)
  have h₂ := neg_le_abs (Real.log c)
  gcongr
  rw [abs_le]
  constructor <;> linarith
#print axioms mesh_log_ratio_dominated

open MeasureTheory Set ProbabilityTheory

private theorem normal_le_volume_smul :
    gaussianReal 0 1 ≤ (ENNReal.ofReal (Real.sqrt (2*Real.pi))⁻¹) • (volume : Measure ℝ) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, ← withDensity_const]
  apply withDensity_mono
  filter_upwards with x
  apply ENNReal.ofReal_le_ofReal
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by norm_num)))

private theorem integrable_abs_normal :
    Integrable (fun c : ℝ => |c|) (gaussianReal 0 1) := by
  have h : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal (μ := 0) (v := 1) 1)
  simpa only [id, Real.norm_eq_abs] using h.norm

theorem integrable_log_normal : Integrable Real.log (gaussianReal 0 1) := by
  rw [← integrableOn_univ, ← union_compl_self (Icc (-1:ℝ) 1), integrableOn_union]
  constructor
  · have h : IntegrableOn Real.log (Icc (-1:ℝ) 1) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1:ℝ) ≤ 1)).mp
        intervalIntegral.intervalIntegrable_log'
    apply Integrable.mono_measure (h.smul_measure (c := ENNReal.ofReal (Real.sqrt (2*Real.pi))⁻¹) ENNReal.ofReal_ne_top)
    rw [← Measure.restrict_smul]
    exact Measure.restrict_mono Subset.rfl normal_le_volume_smul
  · apply Integrable.mono' integrable_abs_normal.restrict Real.measurable_log.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with c hc
    have h1 : 1 ≤ |c| := by
      rw [mem_compl_iff, mem_Icc] at hc
      by_contra! hn
      exact hc ⟨(abs_lt.mp hn).1.le, (abs_lt.mp hn).2.le⟩
    rw [Real.norm_eq_abs, ← Real.log_abs, abs_of_nonneg (Real.log_nonneg h1)]
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)

#print axioms integrable_log_normal

theorem measurable_meshCoefficient (k : ℕ) : Measurable (meshCoefficient k) := by
  let N : ℕ := 2^(k+5)
  have hb : Measurable (selectedBin N (mesh_pos k)) := by
    apply measurable_to_countable'
    intro j
    have he : selectedBin N (mesh_pos k) ⁻¹' {j} =
        Real.arctan ⁻¹' Ico (edge N j) (edge N (j.val+1)) := by
      ext x
      exact eq_comm.trans (mem_bin_iff_eq_selected N (mesh_pos k) x j).symm
    rw [he]
    exact Real.continuous_arctan.measurable measurableSet_Ico
  change Measurable fun c => slope N (selectedBin N (mesh_pos k) c)
  exact (Measurable.of_discrete (f := slope N)).comp hb

theorem mesh_log_ratio_integral_converges :
    Tendsto (fun k : ℕ => ∫ c : ℝ, 2 * |Real.log (meshCoefficient k c / c)|
      ∂gaussianReal 0 1) atTop (𝓝 0) := by
  let μ := gaussianReal 0 1
  have h0 : ∀ᵐ c : ℝ ∂μ, c ≠ 0 := by
    apply (gaussianReal_absolutelyContinuous 0 (v := 1) one_ne_zero).ae_le
    exact ae_iff.mpr (by simp)
  have hI : Integrable (fun c : ℝ => 2*(2+2*|c|+|Real.log c|)) μ := by
    have hl : Integrable (fun c => |Real.log c|) μ := by
      simpa only [Real.norm_eq_abs] using integrable_log_normal.norm
    exact ((integrable_const (2:ℝ)).add (integrable_abs_normal.const_mul 2) |>.add hl).const_mul 2
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun k c => 2*|Real.log (meshCoefficient k c / c)|)
    (f := fun _ => (0:ℝ)) (fun c => 2*(2+2*|c|+|Real.log c|))
    (fun k => by
      have hm := (measurable_meshCoefficient k).div measurable_id
      exact ((Real.measurable_log.comp hm).abs.const_mul 2).aestronglyMeasurable)
    hI (fun k => by
      filter_upwards [h0] with c hc
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mesh_log_ratio_dominated k c hc)
    (by filter_upwards [h0] with c hc; exact mesh_log_ratio_converges c hc)
  simpa only [integral_zero] using h

#print axioms mesh_log_ratio_integral_converges

private theorem integrable_logAmp_mesh (k : ℕ) (θ : ℝ) :
    Integrable (fun c => logAmp (meshCoefficient k c) θ) (gaussianReal 0 1) := by
  let N : ℕ := 2^(k+5)
  let g : Fin N → ℝ := fun j => logAmp (slope N j) θ
  have hC : ∀ (j : Fin N), |g j| ≤ ∑ i : Fin N, |g i| := by
    intro j
    exact Finset.single_le_sum (fun i _ => abs_nonneg (g i)) (Finset.mem_univ j)
  have hfg : Measurable (fun c => logAmp (meshCoefficient k c) θ) := by
    have h : Measurable (fun c => logAmp c θ) := by unfold logAmp; fun_prop
    exact h.comp (measurable_meshCoefficient k)
  apply Integrable.mono' (integrable_const (∑ i : Fin N, |g i|)) hfg.aestronglyMeasurable
  filter_upwards with c
  simpa only [Real.norm_eq_abs, g, meshCoefficient, meshAngle, slope] using hC (selectedBin N (mesh_pos k) c)

private theorem integrable_logRatio_mesh (k : ℕ) :
    Integrable (fun c : ℝ => 2*|Real.log (meshCoefficient k c / c)|) (gaussianReal 0 1) := by
  let μ := gaussianReal 0 1
  have hl : Integrable (fun c => |Real.log c|) μ := by
    simpa only [Real.norm_eq_abs] using integrable_log_normal.norm
  have hI := ((integrable_const (μ := μ) (2:ℝ)).add (integrable_abs_normal.const_mul 2)
    |>.add hl).const_mul 2
  apply Integrable.mono' hI
  · exact ((Real.measurable_log.comp ((measurable_meshCoefficient k).div measurable_id)).abs.const_mul 2).aestronglyMeasurable
  · have h0 : ∀ᵐ c : ℝ ∂μ, c ≠ 0 := by
      apply (gaussianReal_absolutelyContinuous 0 (v := 1) one_ne_zero).ae_le
      exact ae_iff.mpr (by simp)
    filter_upwards [h0] with c hc
    simpa only [Real.norm_eq_abs, Pi.add_apply, abs_of_nonneg (show 0 ≤ 2*|Real.log (meshCoefficient k c / c)| by positivity)] using
      mesh_log_ratio_dominated k c hc

theorem integrable_logAmp_normal (θ : ℝ) :
    Integrable (fun c => logAmp c θ) (gaussianReal 0 1) := by
  let μ := gaussianReal 0 1
  have hd : Integrable (fun c => logAmp (meshCoefficient 0 c) θ-logAmp c θ) μ := by
    apply Integrable.mono' (integrable_logRatio_mesh 0)
    · have h : Measurable (fun c => logAmp c θ) := by unfold logAmp; fun_prop
      exact ((h.comp (measurable_meshCoefficient 0)).sub h).aestronglyMeasurable
    · have h0 : ∀ᵐ c : ℝ ∂μ, c ≠ 0 := by
        apply (gaussianReal_absolutelyContinuous 0 (v := 1) one_ne_zero).ae_le
        exact ae_iff.mpr (by simp)
      filter_upwards [h0] with c hc
      simpa only [Real.norm_eq_abs] using mesh_logAmp_uniform_bound 0 c θ hc
  convert (integrable_logAmp_mesh 0 θ).sub hd using 1
  ext c
  simp

noncomputable def amplificationTrue (θ : ℝ) : ℝ :=
  ∫ c : ℝ, logAmp c θ ∂gaussianReal 0 1

theorem amplification_uniform_error (k : ℕ) (θ : ℝ) :
    |amplification (2^(k+5)) θ-amplificationTrue θ| ≤
      ∫ c : ℝ, 2*|Real.log (meshCoefficient k c / c)| ∂gaussianReal 0 1 := by
  let μ := gaussianReal 0 1
  have he : amplification (2^(k+5)) θ =
      ∫ c : ℝ, logAmp (meshCoefficient k c) θ ∂μ := by
    simpa only [amplification, logAmp, meshCoefficient, meshAngle, slope, id] using
      (integral_of_selectedBin (2^(k+5)) (mesh_pos k) id measurable_id
        (fun j => logAmp (slope (2^(k+5)) j) θ)).symm
  rw [he, amplificationTrue, ← integral_sub (integrable_logAmp_mesh k θ) (integrable_logAmp_normal θ),
    ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (integrable_logRatio_mesh k)
  have h0 : ∀ᵐ c : ℝ ∂μ, c ≠ 0 := by
    apply (gaussianReal_absolutelyContinuous 0 (v := 1) one_ne_zero).ae_le
    exact ae_iff.mpr (by simp)
  filter_upwards [h0] with c hc
  simpa only [Real.norm_eq_abs] using mesh_logAmp_uniform_bound k c θ hc
#print axioms amplification_uniform_error

private theorem logAmp_continuous_angle (c : ℝ) (hc : c ≠ 0) :
    Continuous (logAmp c) := by
  unfold logAmp
  apply Continuous.log (by fun_prop)
  intro θ
  apply (Real.sqrt_pos.2 ?_).ne'
  by_cases hy : Real.sin θ = 0
  · have hx : Real.cos θ ≠ 0 := by
      intro hn
      have h := Real.sin_sq_add_cos_sq θ
      rw [hy, hn] at h
      norm_num at h
    have hz : c*Real.cos θ+Real.sin θ ≠ 0 := by simpa [hy] using mul_ne_zero hc hx
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hz)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hy) (sq_nonneg _)

theorem amplification_continuous_of_even (N : ℕ) (hN : Even N) :
    Continuous (amplification N) := by
  apply continuous_finset_sum
  intro j _
  have h := logAmp_continuous_angle (slope N j) (slope_ne_zero_of_even N hN j)
  exact continuous_const.mul h

theorem amplification_tendstoUniformly :
    TendstoUniformly (fun k : ℕ => amplification (2^(k+5))) amplificationTrue atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [mesh_log_ratio_integral_converges (Iio_mem_nhds hε)] with k hk θ
  rw [dist_comm, Real.dist_eq]
  exact (amplification_uniform_error k θ).trans_lt hk

theorem amplificationTrue_continuous : Continuous amplificationTrue := by
  apply amplification_tendstoUniformly.continuous
  apply Filter.Eventually.frequently
  filter_upwards with k
  apply amplification_continuous_of_even
  rw [show k+5 = k+4+1 by omega, pow_succ]
  exact even_two.mul_left _

theorem midpoint_mem_closed (N : ℕ) (hN : 0 < N) (j : Fin N) :
    (edge N j+edge N (j.val+1))/2 ∈ Icc (-(Real.pi/2)) (Real.pi/2) := by
  have hL : edge N 0 = -(Real.pi/2) := by simp [edge]; ring
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hR : edge N N = Real.pi/2 := by simp [edge, hn]; ring
  have h₁ := edge_mono N hN (show 0 ≤ j.val by omega)
  have h₂ := edge_mono N hN (show j.val + 1 ≤ N by omega)
  have h₃ := edge_mono N hN (show j.val ≤ j.val + 1 by omega)
  rw [hL] at h₁
  rw [hR] at h₂
  exact ⟨by linarith, by linarith⟩

theorem transition_mesh_uniform_error (H : ℝ → ℝ) (hH : Continuous H) :
    ∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ (f : ℝ → ℝ), Measurable f →
      |(∑ j : Fin (2^(k+5)), binMass (2^(k+5)) j f *
        H ((edge (2^(k+5)) j + edge (2^(k+5)) (j.val + 1))/2)) -
       ∫ c : ℝ, H (Real.arctan (f c)) ∂gaussianReal 0 1| ≤ ε := by
  intro ε hε
  let J := Icc (-(Real.pi/2)) (Real.pi/2)
  have hu : UniformContinuousOn H J :=
    isCompact_Icc.uniformContinuousOn_of_continuous hH.continuousOn
  obtain ⟨δ,hδ,hMod⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
  have hp := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)
  have hd : Tendsto (fun k : ℕ => 2*((2^(k+5):ℕ):ℝ)) atTop atTop := by
    have hh := Tendsto.const_mul_atTop (show (0:ℝ)<64 by norm_num) hp
    convert hh using 1
    funext k
    push_cast
    rw [pow_add]
    ring
  have hlim : Tendsto (fun k : ℕ => Real.pi/(2*((2^(k+5):ℕ):ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hd
  filter_upwards [hlim (Iio_mem_nhds hδ)] with k hk f hf
  let N : ℕ := 2^(k+5)
  let mid (j : Fin N) := (edge N j+edge N (j.val+1))/2
  let g (j : Fin N) := H (mid j)
  rw [← integral_of_selectedBin N (mesh_pos k) f hf g]
  have hTrue : Integrable (fun c => H (Real.arctan (f c))) (gaussianReal 0 1) := by
    obtain ⟨C,hC⟩ := (isCompact_Icc.image_of_continuousOn (f := H) hH.continuousOn).isBounded.exists_norm_le
    apply Integrable.mono' (integrable_const C)
    · exact (hH.measurable.comp (Real.continuous_arctan.measurable.comp hf)).aestronglyMeasurable
    · filter_upwards with c
      exact hC _ ⟨_,mem_Icc_of_Ioo (Real.arctan_mem_Ioo (f c)),rfl⟩
  have hDisc : Integrable (fun c => g (selectedBin N (mesh_pos k) (f c))) (gaussianReal 0 1) := by
    have hSel : Measurable fun c => selectedBin N (mesh_pos k) (f c) := by
      apply measurable_to_countable'
      intro j
      have he : (fun c => selectedBin N (mesh_pos k) (f c)) ⁻¹' {j} =
          (fun c => Real.arctan (f c)) ⁻¹' Ico (edge N j) (edge N (j.val+1)) := by
        ext c
        exact eq_comm.trans (mem_bin_iff_eq_selected N (mesh_pos k) (f c) j).symm
      rw [he]
      exact (Real.continuous_arctan.measurable.comp hf) measurableSet_Ico
    apply Integrable.mono' (integrable_const (∑ i : Fin N, |g i|))
      ((Measurable.of_discrete (f := g)).comp hSel).aestronglyMeasurable
    filter_upwards with c
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (fun i _ => abs_nonneg (g i)) (Finset.mem_univ _)
  rw [← integral_sub hDisc hTrue, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ _ : ℝ, ε ∂gaussianReal 0 1 := by
      apply norm_integral_le_of_norm_le (integrable_const ε)
      filter_upwards with c
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      have hD : dist (mid (selectedBin N (mesh_pos k) (f c))) (Real.arctan (f c)) < δ := by
        rw [Real.dist_eq]
        exact (angle_round_error _ (mesh_pos k) _ _ (mem_selectedBin _ (mesh_pos k) (f c))).trans_lt hk
      exact (hMod _ (midpoint_mem_closed N (mesh_pos k) _) _ (mem_Icc_of_Ioo (Real.arctan_mem_Ioo _)) hD).le
    _ = ε := by simp
#print axioms amplificationTrue_continuous
#print axioms transition_mesh_uniform_error

private theorem edge_mem_closed (N : ℕ) (hN : 0 < N) (j : ℕ) (hj : j ≤ N) :
    edge N j ∈ Icc (-(Real.pi/2)) (Real.pi/2) := by
  have hL : edge N 0 = -(Real.pi/2) := by simp [edge]; ring
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hR : edge N N = Real.pi/2 := by simp [edge, hn]; ring
  exact ⟨hL ▸ edge_mono N hN (Nat.zero_le _), hR ▸ edge_mono N hN hj⟩

private theorem midpoint_distances (N : ℕ) (hN : 0 < N) (j : Fin N) :
    let m := (edge N j+edge N (j.val+1))/2
    dist (edge N j) m = Real.pi/(2*(N:ℝ)) ∧
    dist (edge N (j.val+1)) m = Real.pi/(2*(N:ℝ)) := by
  dsimp
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hw : edge N (j.val+1) - edge N j = Real.pi/(N:ℝ) := by
    simp only [edge, Nat.cast_add, Nat.cast_one]
    field_simp [hn.ne']; ring
  have hm := edge_mono N hN (show j.val ≤ j.val+1 by omega)
  simp only [Real.dist_eq]
  rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
  have hmul : Real.pi/(2*(N:ℝ)) = (Real.pi/(N:ℝ))/2 := by
    field_simp [hn.ne']
  rw [hmul, ← hw]
  constructor <;> ring

theorem disjoint_of_continuous_residual (C : ℝ) (hC : C < 5588265/100000000)
    (H : ℝ → ℝ) (hH : Continuous H)
    (hres : ∀ θ ∈ Icc (-(Real.pi/2)) (Real.pi/2), Real.tan θ ≠ 0 →
      amplificationTrue θ + (∫ c : ℝ, H (Real.arctan (1+c/Real.tan θ)) ∂gaussianReal 0 1)
        - H θ ≤ C) :
    ¬ (∃ ρ L : ℝ, 1 < ρ ∧ ρ ^ 3 = ρ ^ 2 + 1 ∧
    Tendsto (fun n : ℕ => Real.log (b n : ℝ) / ρ ^ n) atTop (𝓝 L) ∧
    ∃ column : ℕ → ℝ, (∀ k, IsColumnEntry (2 ^ (k + 5)) (column k)) ∧
      Tendsto column atTop (𝓝 (Real.exp L))) := by
  apply disjoint_of_eventual_residual C hC
  intro ε hε
  have h₀ := mesh_log_ratio_integral_converges (Iio_mem_nhds (show 0 < ε/3 by positivity))
  have h₁ := transition_mesh_uniform_error H hH (ε/3) (by positivity)
  have hu := (isCompact_Icc (a := -(Real.pi/2)) (b := Real.pi/2)).uniformContinuousOn_of_continuous
    amplificationTrue_continuous.continuousOn
  obtain ⟨δ,hδ,hδ'⟩ := Metric.uniformContinuousOn_iff.1 hu (ε/3) (by positivity)
  have hp := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)
  have hd : Tendsto (fun k : ℕ => 2*((2^(k+5):ℕ):ℝ)) atTop atTop := by
    have hh := Tendsto.const_mul_atTop (show (0:ℝ)<64 by norm_num) hp
    convert hh using 1
    funext k
    push_cast
    rw [pow_add]
    ring
  have hlim : Tendsto (fun k : ℕ => Real.pi/(2*((2^(k+5):ℕ):ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hd
  filter_upwards [h₀,h₁,hlim (Iio_mem_nhds hδ)] with k hk₀ hk₁ hk₂
  let N := 2^(k+5)
  let mid (j : Fin N) := (edge N j+edge N (j.val+1))/2
  have hE : Even N := by
    dsimp [N]
    rw [show k+5 = k+4+1 by omega,pow_succ]
    exact even_two.mul_left _
  have hb (i : Fin N) (j : ℕ) (hj : j ≤ N) (hj' : dist (edge N j) (mid i) < δ) :
      amplification N (edge N j) + (∑ t : Fin N, transition N i t * H (mid t))
       - H (mid i) ≤ C + ε := by
    have he := amplification_uniform_error k (edge N j)
    have ht : dist (amplificationTrue (edge N j)) (amplificationTrue (mid i)) < ε/3 :=
      hδ' _ (edge_mem_closed N (mesh_pos k) j hj) _ (midpoint_mem_closed N (mesh_pos k) i) hj'
    have hg := hk₁ (fun c => 1+c/slope N i) (by fun_prop)
    have hr := hres (mid i) (midpoint_mem_closed N (mesh_pos k) i)
      (slope_ne_zero_of_even N hE i)
    rw [Real.dist_eq] at ht
    dsimp only [transition] at ⊢
    change |(∑ t : Fin N, binMass N t (fun c => 1+c/slope N i)*H (mid t)) -
      (∫ c : ℝ, H (Real.arctan (1+c/slope N i)) ∂gaussianReal 0 1)| ≤ ε/3 at hg
    change amplificationTrue (mid i) + (∫ c : ℝ, H (Real.arctan (1+c/slope N i)) ∂gaussianReal 0 1) -
      H (mid i) ≤ C at hr
    change (∫ c : ℝ, 2*|Real.log (meshCoefficient k c / c)| ∂gaussianReal 0 1) < ε/3 at hk₀
    change |amplification N (edge N j)-amplificationTrue (edge N j)| ≤ _ at he
    linarith [(le_abs_self _).trans he, (le_abs_self _).trans_lt ht, (le_abs_self _).trans hg]
  refine ⟨fun j => H (mid j), ?_, ?_⟩
  · intro i
    exact hb i i.val i.isLt.le ((midpoint_distances N (mesh_pos k) i).1 ▸ hk₂)
  · intro i
    exact hb i (i.val+1) (by omega) ((midpoint_distances N (mesh_pos k) i).2 ▸ hk₂)

#print axioms disjoint_of_continuous_residual

/-- On each nonvertical, nonhorizontal ray, the high-angle chart can use cotangent
without hiding the normalization of the incoming unit vector. -/
theorem logAmp_cot_chart (c θ : ℝ) (hs : Real.sin θ ≠ 0) :
    logAmp c θ =
      Real.log (Real.sqrt (1+(1+(Real.cos θ/Real.sin θ)*c)^2)) -
      Real.log (Real.sqrt (1+(Real.cos θ/Real.sin θ)^2)) := by
  let u := Real.cos θ/Real.sin θ
  have hNorm : Real.sin θ^2 * (1+u^2) = 1 := by
    dsimp [u]
    field_simp [hs]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hOcc : Real.sin θ^2 + (c*Real.cos θ+Real.sin θ)^2 =
      Real.sin θ^2 * (1+(1+u*c)^2) := by
    dsimp [u]
    field_simp [hs]
    ring
  have hSin : 0 < Real.sin θ^2 := sq_pos_of_ne_zero hs
  unfold logAmp
  change Real.log (Real.sqrt (Real.sin θ^2 + (c*Real.cos θ+Real.sin θ)^2)) =
    Real.log (Real.sqrt (1+(1+u*c)^2)) - Real.log (Real.sqrt (1+u^2))
  rw [hOcc, Real.sqrt_mul hSin.le,
      Real.log_mul (Real.sqrt_pos.2 hSin).ne' (Real.sqrt_pos.2 (by positivity)).ne']
  have h := congrArg (fun x => Real.log (Real.sqrt x)) hNorm
  rw [Real.sqrt_mul hSin.le,
      Real.log_mul (Real.sqrt_pos.2 hSin).ne' (Real.sqrt_pos.2 (by positivity)).ne',
      Real.sqrt_one, Real.log_one] at h
  linarith

theorem logAmp_tan_chart (c θ : ℝ) (hc : Real.cos θ ≠ 0) (hs : Real.sin θ ≠ 0) :
    logAmp c θ =
      Real.log (Real.sqrt ((Real.tan θ)^2+(c+Real.tan θ)^2)) -
      Real.log (Real.sqrt (1+(Real.tan θ)^2)) := by
  let t := Real.tan θ
  have hNorm : Real.cos θ^2*(1+t^2) = 1 := by
    dsimp [t]
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hc]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hOcc : Real.sin θ^2+(c*Real.cos θ+Real.sin θ)^2 =
      Real.cos θ^2*(t^2+(c+t)^2) := by
    dsimp [t]
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hc]
  have ht : t ≠ 0 := by
    dsimp [t]
    rw [Real.tan_eq_sin_div_cos]
    exact div_ne_zero hs hc
  have hp : 0 < t^2+(c+t)^2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ht) (sq_nonneg _)
  have hCos : 0 < Real.cos θ^2 := sq_pos_of_ne_zero hc
  unfold logAmp
  change Real.log (Real.sqrt (Real.sin θ^2+(c*Real.cos θ+Real.sin θ)^2)) =
    Real.log (Real.sqrt (t^2+(c+t)^2)) - Real.log (Real.sqrt (1+t^2))
  rw [hOcc, Real.sqrt_mul hCos.le, Real.log_mul (Real.sqrt_pos.2 hCos).ne' (Real.sqrt_pos.2 hp).ne']
  have h := congrArg (fun x => Real.log (Real.sqrt x)) hNorm
  rw [Real.sqrt_mul hCos.le,
      Real.log_mul (Real.sqrt_pos.2 hCos).ne' (Real.sqrt_pos.2 (by positivity)).ne',
      Real.sqrt_one, Real.log_one] at h
  linarith

#print axioms logAmp_cot_chart
#print axioms logAmp_tan_chart

private theorem integrable_normal_projective (H f : ℝ → ℝ) (hH : Continuous H)
    (hf : Measurable f) : Integrable (fun c => H (Real.arctan (f c))) (gaussianReal 0 1) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.image_of_continuousOn (f := H)
      (s := Icc (-(Real.pi/2)) (Real.pi/2)) hH.continuousOn).isBounded.exists_norm_le
  apply Integrable.mono' (integrable_const C)
  · exact (hH.measurable.comp (Real.continuous_arctan.measurable.comp hf)).aestronglyMeasurable
  · filter_upwards with c
    exact hC _ ⟨_,mem_Icc_of_Ioo (Real.arctan_mem_Ioo (f c)),rfl⟩

noncomputable def gaussianResidual (H : ℝ → ℝ) (θ : ℝ) : ℝ :=
  amplificationTrue θ + (∫ c : ℝ, H (Real.arctan (1+c/Real.tan θ)) ∂gaussianReal 0 1) - H θ

theorem gaussianResidual_cot_chart (H : ℝ → ℝ) (hH : Continuous H) (θ : ℝ)
    (hs : Real.sin θ ≠ 0) :
    gaussianResidual H θ =
      let u := Real.cos θ/Real.sin θ
      (∫ c : ℝ, Real.log (Real.sqrt (1+(1+u*c)^2)) + H (Real.arctan (1+u*c))
        ∂gaussianReal 0 1) - Real.log (Real.sqrt (1+u^2)) - H θ := by
  let u := Real.cos θ/Real.sin θ
  let a := Real.log (Real.sqrt (1+u^2))
  have hdiv (c : ℝ) : c/Real.tan θ = u*c := by
    rw [Real.tan_eq_sin_div_cos, div_div_eq_mul_div]
    dsimp [u]
    rw [div_mul_eq_mul_div, mul_comm]
  have he : (fun c => Real.log (Real.sqrt (1+(1+u*c)^2))) = fun c => logAmp c θ+a := by
    funext c
    linarith [logAmp_cot_chart c θ hs]
  have hG : Integrable (fun c => logAmp c θ+a) (gaussianReal 0 1) :=
    (integrable_logAmp_normal θ).add (integrable_const a)
  have hP := integrable_normal_projective H (fun c => 1+u*c) hH (by fun_prop)
  unfold gaussianResidual amplificationTrue
  change _ = (∫ c : ℝ, Real.log (Real.sqrt (1+(1+u*c)^2)) + H (Real.arctan (1+u*c))
    ∂gaussianReal 0 1) - a - H θ
  simp_rw [hdiv]
  have hEq : (fun c : ℝ => Real.log (Real.sqrt (1+(1+u*c)^2)) + H (Real.arctan (1+u*c))) =
      (fun c : ℝ => (logAmp c θ+a) + H (Real.arctan (1+u*c))) := by
    funext c
    rw [congrFun he c]
  rw [hEq]
  rw [integral_add hG hP, integral_add (integrable_logAmp_normal θ) (integrable_const a)]
  simp only [integral_const, probReal_univ, one_smul]
  ring

theorem logAmp_neg_chart (c θ : ℝ) : logAmp c (-θ) = logAmp (-c) θ := by
  unfold logAmp
  rw [Real.sin_neg, Real.cos_neg, neg_sq]
  congr 2
  ring

#print axioms gaussianResidual_cot_chart
#print axioms logAmp_neg_chart

theorem gaussian_integral_neg (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ c : ℝ, f (-c) ∂gaussianReal 0 1) = ∫ c : ℝ, f c ∂gaussianReal 0 1 := by
  have he : (gaussianReal 0 1).map (fun c => -c) = gaussianReal 0 1 := by
    simpa only [neg_zero] using (gaussianReal_map_neg (μ := 0) (v := 1))
  rw [← integral_map (by fun_prop : AEMeasurable (fun c : ℝ => -c) (gaussianReal 0 1))
    (hf.aestronglyMeasurable), he]

theorem gaussianResidual_even (H : ℝ → ℝ) (hH : Continuous H) (hE : Function.Even H) :
    Function.Even (gaussianResidual H) := by
  intro θ
  have h₁ : amplificationTrue (-θ) = amplificationTrue θ := by
    unfold amplificationTrue
    simp_rw [logAmp_neg_chart]
    exact gaussian_integral_neg (fun c => logAmp c θ) (by unfold logAmp; fun_prop)
  have h₂ (c : ℝ) : 1 + c/Real.tan (-θ) = 1 + (-c)/Real.tan θ := by
    rw [Real.tan_neg, div_neg, neg_div]
  unfold gaussianResidual
  simp_rw [h₁,h₂,hE θ]
  rw [gaussian_integral_neg (fun c => H (Real.arctan (1+c/Real.tan θ))) (by fun_prop)]

#print axioms gaussianResidual_even

theorem gaussianResidual_tan_chart (H : ℝ → ℝ) (hH : Continuous H) (θ : ℝ)
    (hc : Real.cos θ ≠ 0) (hs : Real.sin θ ≠ 0) :
    gaussianResidual H θ =
      let t := Real.tan θ
      (∫ z : ℝ, gaussianPDFReal t 1 z *
        (Real.log (Real.sqrt (t^2+z^2)) + H (Real.arctan (z/t)))) -
        Real.log (Real.sqrt (1+t^2)) - H θ := by
  let t := Real.tan θ
  let a := Real.log (Real.sqrt (1+t^2))
  let g : ℝ → ℝ := fun z => Real.log (Real.sqrt (t^2+z^2)) + H (Real.arctan (z/t))
  have ht : t ≠ 0 := by
    dsimp [t]
    rw [Real.tan_eq_sin_div_cos]
    exact div_ne_zero hs hc
  have hq (c : ℝ) : (c+t)/t = 1+c/t := by
    rw [add_div, div_self ht, add_comm]
  have hEq : (fun c : ℝ => g (c+t)) =
      (fun c : ℝ => (logAmp c θ+a) + H (Real.arctan (1+c/t))) := by
    funext c
    dsimp only [g, a]
    rw [hq]
    linarith [logAmp_tan_chart c θ hc hs]
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hh : (∫ c : ℝ, g (c+t) ∂gaussianReal 0 1) = ∫ z : ℝ, g z ∂gaussianReal t 1 := by
    rw [← integral_map (by fun_prop : AEMeasurable (fun c : ℝ => c+t) (gaussianReal 0 1))
      hg.aestronglyMeasurable, gaussianReal_map_add_const, zero_add]
  have hP := integrable_normal_projective H (fun c : ℝ => 1+c/t) hH (by fun_prop)
  have hG : Integrable (fun c => logAmp c θ+a) (gaussianReal 0 1) :=
    (integrable_logAmp_normal θ).add (integrable_const a)
  unfold gaussianResidual amplificationTrue
  change _ = (∫ z : ℝ, gaussianPDFReal t 1 z * g z) - a - H θ
  rw [← show (∫ z : ℝ, g z ∂gaussianReal t 1) = (∫ z : ℝ, gaussianPDFReal t 1 z * g z) from
    integral_gaussianReal_eq_integral_smul one_ne_zero, ← hh, hEq,
    integral_add hG hP, integral_add (integrable_logAmp_normal θ) (integrable_const a)]
  simp only [integral_const, probReal_univ, one_smul]
  ring

#print axioms gaussianResidual_tan_chart

theorem normal_density_fold_even (t : ℝ) (g : ℝ → ℝ) (hg : Function.Even g)
    (hI : Integrable (fun z => gaussianPDFReal t 1 z * g z)) :
    (∫ z : ℝ, gaussianPDFReal t 1 z * g z) =
      ∫ z in Ioi (0:ℝ), (gaussianPDFReal t 1 z + gaussianPDFReal (-t) 1 z) * g z := by
  let f : ℝ → ℝ := fun z => gaussianPDFReal t 1 z * g z
  have hp : MeasurePreserving (fun z : ℝ => -z) volume volume :=
    Measure.measurePreserving_neg _
  let en : ℝ ≃ₜ ℝ := Homeomorph.neg ℝ
  have hemb : MeasurableEmbedding (fun z : ℝ => -z) :=
    en.toMeasurableEquiv.measurableEmbedding
  have hpre : (fun z : ℝ => -z) ⁻¹' Iio (0:ℝ) = Ioi (0:ℝ) := by
    ext z
    simp
  have hRef : (∫ z in Ioi (0:ℝ), f (-z)) = ∫ z in Iio (0:ℝ), f z := by
    have h := hp.setIntegral_preimage_emb hemb f (Iio (0:ℝ))
    rwa [hpre] at h
  have hflip (z : ℝ) : f (-z) = gaussianPDFReal (-t) 1 z * g z := by
    dsimp [f]
    rw [hg z]
    unfold gaussianPDFReal
    rw [show (-z-t)^2 = (z-(-t))^2 by ring]
  have hNeg : Integrable (fun z => f (-z)) := (hp.integrable_comp hI.aestronglyMeasurable).2 hI
  have hSplit := (integral_add_compl (s := Iic (0:ℝ)) measurableSet_Iic hI).symm
  rw [compl_Iic, integral_Iic_eq_integral_Iio, ← hRef] at hSplit
  calc
    (∫ z : ℝ, f z) = (∫ z in Ioi (0:ℝ), f z) + (∫ z in Ioi (0:ℝ), f (-z)) :=
      hSplit.trans (add_comm ..)
    _ = ∫ z in Ioi (0:ℝ), (gaussianPDFReal t 1 z + gaussianPDFReal (-t) 1 z)*g z := by
      rw [← integral_add hI.restrict hNeg.restrict]
      funext
      simp only [hflip, f, add_mul]

#print axioms normal_density_fold_even

theorem gaussianResidual_tan_chart_folded (H : ℝ → ℝ) (hH : Continuous H)
    (hE : Function.Even H) (θ : ℝ) (hc : Real.cos θ ≠ 0) (hs : Real.sin θ ≠ 0) :
    gaussianResidual H θ =
      let t := Real.tan θ
      (∫ z in Ioi (0:ℝ), (gaussianPDFReal t 1 z + gaussianPDFReal (-t) 1 z) *
        (Real.log (Real.sqrt (t^2+z^2)) + H (Real.arctan (z/t)))) -
        Real.log (Real.sqrt (1+t^2)) - H θ := by
  let t := Real.tan θ
  let a := Real.log (Real.sqrt (1+t^2))
  let g : ℝ → ℝ := fun z => Real.log (Real.sqrt (t^2+z^2)) + H (Real.arctan (z/t))
  have ht : t ≠ 0 := by
    dsimp [t]
    rw [Real.tan_eq_sin_div_cos]
    exact div_ne_zero hs hc
  have hq (c : ℝ) : (c+t)/t = 1+c/t := by
    rw [add_div, div_self ht, add_comm]
  have hEq : (fun c : ℝ => g (c+t)) =
      (fun c : ℝ => (logAmp c θ+a) + H (Real.arctan (1+c/t))) := by
    funext c
    dsimp only [g,a]
    rw [hq]
    linarith [logAmp_tan_chart c θ hc hs]
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hP := integrable_normal_projective H (fun c : ℝ => 1+c/t) hH (by fun_prop)
  have hG : Integrable (fun c => logAmp c θ+a) (gaussianReal 0 1) :=
    (integrable_logAmp_normal θ).add (integrable_const a)
  have hinn : Integrable (fun c : ℝ => g (c+t)) (gaussianReal 0 1) := by
    rw [hEq]
    exact hG.add hP
  have hin : Integrable g (gaussianReal t 1) := by
    have h := (integrable_map_measure (f := fun c : ℝ => c+t)
      hg.aestronglyMeasurable (by fun_prop)).2 hinn
    rwa [gaussianReal_map_add_const, zero_add] at h
  have hId : Integrable (fun z => gaussianPDFReal t 1 z*g z) := by
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero] at hin
    have hpdf := (integrable_withDensity_iff_integrable_smul'
      (measurable_gaussianPDF t 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)).1 hin
    simpa only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul] using hpdf
  have hgE : Function.Even g := by
    intro z
    dsimp only [g]
    rw [neg_sq, neg_div, Real.arctan_neg, hE]
  have hf := normal_density_fold_even t g hgE hId
  rw [gaussianResidual_tan_chart H hH θ hc hs]
  exact congrArg (fun x => x-a-H θ) hf

#print axioms gaussianResidual_tan_chart_folded

private theorem integral_fold_volume (f : ℝ → ℝ) (hI : Integrable f) :
    (∫ x, f x) = ∫ x in Ioi (0:ℝ), f x + f (-x) := by
  have hp : MeasurePreserving (fun z : ℝ => -z) volume volume := Measure.measurePreserving_neg _
  let en : ℝ ≃ₜ ℝ := Homeomorph.neg ℝ
  have hemb : MeasurableEmbedding (fun z : ℝ => -z) := en.toMeasurableEquiv.measurableEmbedding
  have hRef : (∫ z in Ioi (0:ℝ), f (-z)) = ∫ z in Iio (0:ℝ), f z := by
    have h := hp.setIntegral_preimage_emb hemb f (Iio (0:ℝ))
    have hpre : (fun z : ℝ => -z) ⁻¹' Iio (0:ℝ) = Ioi (0:ℝ) := by ext z; simp
    rwa [hpre] at h
  have hNeg : Integrable (fun z => f (-z)) := (hp.integrable_comp hI.aestronglyMeasurable).2 hI
  have hSplit := (integral_add_compl (s := Iic (0:ℝ)) measurableSet_Iic hI).symm
  rw [compl_Iic, integral_Iic_eq_integral_Iio, ← hRef] at hSplit
  rw [integral_add hI.restrict hNeg.restrict, hSplit, add_comm]

private theorem integral_exp_chart (g : ℝ → ℝ) :
    (∫ x in Ioi (0:ℝ), g x) = ∫ v : ℝ, Real.exp v * g (Real.exp v) := by
  have he : Real.exp '' (univ : Set ℝ) = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨y,_,rfl⟩
      exact Real.exp_pos _
    · intro hx
      exact ⟨Real.log x, trivial, Real.exp_log hx⟩
  rw [← he]
  have hh := integral_image_eq_integral_abs_deriv_smul (s := (univ : Set ℝ)) MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn g
  simpa only [Measure.restrict_univ, abs_of_pos (Real.exp_pos _), smul_eq_mul] using hh

noncomputable def highK (h : ℝ → ℝ) (x : ℝ) :=
  Real.log (1+x^2)/2+h (Real.arctan |x|)

noncomputable def highJoined (h : ℝ → ℝ) (u v : ℝ) :=
  (1/Real.sqrt (2*Real.pi))*Real.exp v*Real.exp (-(Real.exp v)^2/2)*
    (highK h (1-u*Real.exp v)+highK h (1+u*Real.exp v))

theorem gaussianResidual_high_log_chart (H : ℝ → ℝ) (hH : Continuous H)
    (hE : Function.Even H) (θ : ℝ) (hs : Real.sin θ ≠ 0) :
    gaussianResidual H θ =
      let u := Real.cos θ/Real.sin θ
      (∫ v : ℝ, highJoined H u v) - Real.log (Real.sqrt (1+u^2)) - H θ := by
  let u := Real.cos θ/Real.sin θ
  let g : ℝ → ℝ := fun x => highK H (1+u*x)
  have hEq (x : ℝ) : Real.log (Real.sqrt (1+(1+u*x)^2)) + H (Real.arctan (1+u*x)) = g x := by
    dsimp only [g, highK]
    rw [Real.log_sqrt (by positivity)]
    by_cases hx : 0 ≤ 1+u*x
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg (lt_of_not_ge hx), Real.arctan_neg, hE]
  have hg : Integrable g (gaussianReal 0 1) := by
    have hg' : (fun x => g x) = fun x =>
        (logAmp x θ + Real.log (Real.sqrt (1+u^2))) + H (Real.arctan (1+u*x)) := by
      funext x
      rw [← hEq x, logAmp_cot_chart x θ hs]
      ring
    change g = _ at hg'
    rw [hg']
    exact ((integrable_logAmp_normal θ).add (integrable_const _)).add
      (integrable_normal_projective H (fun x : ℝ => 1+u*x) hH (by fun_prop))
  have hI : Integrable (fun x => gaussianPDFReal 0 1 x * g x) := by
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero] at hg
    have hpdf := (integrable_withDensity_iff_integrable_smul'
      (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)).1 hg
    simpa only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul] using hpdf
  rw [gaussianResidual_cot_chart H hH θ hs]
  change (∫ c : ℝ, Real.log (Real.sqrt (1+(1+u*c)^2)) + H (Real.arctan (1+u*c))
    ∂gaussianReal 0 1) - _ - _ = (∫ v : ℝ, highJoined H u v) - _ - _
  simp_rw [hEq]
  rw [integral_gaussianReal_eq_integral_smul (f := g) one_ne_zero]
  simp only [smul_eq_mul]
  rw [integral_fold_volume _ hI, integral_exp_chart]
  congr 2
  apply integral_congr_ae
  filter_upwards with v
  simp only [highJoined,g, gaussianPDFReal, NNReal.coe_one,mul_one,sub_zero,neg_sq,one_div]
  rw [show 1+u*(-Real.exp v) = 1-u*Real.exp v by ring]
  ring
#print axioms gaussianResidual_high_log_chart

noncomputable def lowJoined (h : ℝ → ℝ) (s v : ℝ) :=
  (1/Real.sqrt (2*Real.pi))*Real.exp v*
    Real.exp (-(Real.exp v)^2/2)*Real.exp (-(Real.exp s)^2/2)*
    (Real.exp (Real.exp (v+s))+Real.exp (-Real.exp (v+s)))*
    (s+(Real.log (1+(Real.exp (v-s))^2)/2+h (Real.arctan (Real.exp (v-s)))))

private theorem logAmp_low_chart_norm (s v : ℝ) :
    Real.log (Real.sqrt ((Real.exp s)^2+(Real.exp v)^2)) =
      s+Real.log (1+(Real.exp (v-s))^2)/2 := by
  have hp : Real.exp s ≠ 0 := (Real.exp_pos _).ne'
  have h1 : (Real.exp s)^2+(Real.exp v)^2 =
      (Real.exp s)^2*(1+(Real.exp (v-s))^2) := by
    rw [Real.exp_sub]
    field_simp [hp]
  rw [Real.log_sqrt (by positivity),h1,Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_exp]
  ring

private theorem foldedDensity_em (s v : ℝ) :
    (gaussianPDFReal (Real.exp s) 1 (Real.exp v)+gaussianPDFReal (-Real.exp s) 1 (Real.exp v)) =
      (1/Real.sqrt (2*Real.pi))*Real.exp (-(Real.exp v)^2/2)*
      Real.exp (-(Real.exp s)^2/2)*
      (Real.exp (Real.exp (v+s))+Real.exp (-Real.exp (v+s))) := by
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,one_div]
  rw [show -(Real.exp v-Real.exp s)^2/2 =
    (-(Real.exp v)^2/2+ -(Real.exp s)^2/2)+Real.exp (v+s) by rw [Real.exp_add]; ring,
    show -(Real.exp v-(-Real.exp s))^2/2 =
    (-(Real.exp v)^2/2+ -(Real.exp s)^2/2)+(-Real.exp (v+s)) by rw [Real.exp_add]; ring]
  simp only [Real.exp_add]
  ring

theorem gaussianResidual_low_log_chart (H : ℝ → ℝ) (hH : Continuous H)
    (hE : Function.Even H) (θ s : ℝ) (hc : Real.cos θ ≠ 0) (hs : Real.sin θ ≠ 0)
    (ht : Real.tan θ = Real.exp s) :
    gaussianResidual H θ =
      (∫ v : ℝ, lowJoined H s v) - Real.log (Real.sqrt (1+(Real.exp s)^2)) - H θ := by
  have hfold := gaussianResidual_tan_chart_folded H hH hE θ hc hs
  dsimp only at hfold
  rw [ht,integral_exp_chart] at hfold
  rw [hfold]
  congr 2
  apply integral_congr_ae
  filter_upwards with v
  rw [foldedDensity_em,logAmp_low_chart_norm,← Real.exp_sub]
  unfold lowJoined
  ring

#print axioms gaussianResidual_low_log_chart
private theorem residual_arctan_parameter (H : ℝ → ℝ) (hH : Continuous H)
    (hE : Function.Even H) (C : ℝ)
    (hHi : ∀ u ∈ Icc (0:ℝ) (1/16),
      (∫ v : ℝ, highJoined H u v) - Real.log (Real.sqrt (1+u^2)) -
      H (Real.pi/2-Real.arctan u) ≤ C)
    (hMid : ∀ s ∈ Icc (-31:ℝ) (Real.log 16),
      (∫ v : ℝ, lowJoined H s v) - Real.log (Real.sqrt (1+(Real.exp s)^2)) -
      H (Real.arctan (Real.exp s)) ≤ C)
    (hTiny : ∀ t ∈ Ioc (0:ℝ) (Real.exp (-31)),
      gaussianResidual H (Real.arctan t) ≤ C) :
    ∀ t > 0, gaussianResidual H (Real.arctan t) ≤ C := by
  intro t ht
  by_cases hsmall : t ≤ Real.exp (-31)
  · exact hTiny t ⟨ht,hsmall⟩
  · by_cases hlarge : 16 ≤ t
    · have hsin : Real.sin (Real.arctan t) ≠ 0 := (Real.sin_arctan_pos.2 ht).ne'
      have he := gaussianResidual_high_log_chart H hH hE (Real.arctan t) hsin
      have hparam : Real.cos (Real.arctan t) / Real.sin (Real.arctan t) = t⁻¹ := by
        rw [Real.cos_arctan,Real.sin_arctan]
        have hp : Real.sqrt (1+t^2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
        field_simp [hp,ht.ne']
      dsimp only at he
      rw [hparam] at he
      have hArc : Real.arctan t = Real.pi/2-Real.arctan t⁻¹ := by
        rw [Real.arctan_inv_of_pos ht]
        ring
      have hu : t⁻¹ ∈ Icc (0:ℝ) (1/16) :=
        ⟨(inv_pos.mpr ht).le, by
          rw [← one_div]
          exact (div_le_div_iff₀ ht (by norm_num)).2 (by simpa using hlarge)⟩
      rw [he]
      rw [hArc]
      exact hHi _ hu
    · let s := Real.log t
      have hsin : Real.sin (Real.arctan t) ≠ 0 := (Real.sin_arctan_pos.2 ht).ne'
      have hcos := (Real.cos_arctan_pos t).ne'
      have hs : Real.exp s=t := Real.exp_log ht
      have hse : s ∈ Icc (-31:ℝ) (Real.log 16) := by
        constructor
        · rw [← Real.exp_le_exp,hs]
          exact (lt_of_not_ge hsmall).le
        · exact Real.log_le_log ht (lt_of_not_ge hlarge).le
      rw [gaussianResidual_low_log_chart H hH hE _ s hcos hsin (by rw [Real.tan_arctan,hs])]
      simpa only [hs] using hMid s hse

theorem disjoint_of_chart_residual_bounds (C : ℝ) (hC : C < 5588265/100000000)
    (H : ℝ → ℝ) (hH : Continuous H) (hE : Function.Even H)
    (hHi : ∀ u ∈ Icc (0:ℝ) (1/16),
      (∫ v : ℝ, highJoined H u v) - Real.log (Real.sqrt (1+u^2)) -
      H (Real.pi/2-Real.arctan u) ≤ C)
    (hMid : ∀ s ∈ Icc (-31:ℝ) (Real.log 16),
      (∫ v : ℝ, lowJoined H s v) - Real.log (Real.sqrt (1+(Real.exp s)^2)) -
      H (Real.arctan (Real.exp s)) ≤ C)
    (hTiny : ∀ t ∈ Ioc (0:ℝ) (Real.exp (-31)),
      gaussianResidual H (Real.arctan t) ≤ C) :
    ¬ (∃ ρ L : ℝ, 1 < ρ ∧ ρ ^ 3 = ρ ^ 2 + 1 ∧
      Tendsto (fun n : ℕ => Real.log (b n : ℝ) / ρ ^ n) atTop (𝓝 L) ∧
      ∃ column : ℕ → ℝ, (∀ k, IsColumnEntry (2 ^ (k + 5)) (column k)) ∧
        Tendsto column atTop (𝓝 (Real.exp L))) := by
  apply disjoint_of_continuous_residual C hC H hH
  intro θ hθ ht
  change gaussianResidual H θ ≤ C
  have hr : gaussianResidual H |θ| = gaussianResidual H θ := by
    rcases le_total 0 θ with hp|hn
    · rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos hn,gaussianResidual_even H hH hE]
  rw [← hr]
  have hc : Real.cos |θ| ≠ 0 := by
    have hs : Real.cos θ ≠ 0 := by
      intro hz
      apply ht
      rw [Real.tan_eq_sin_div_cos,hz,div_zero]
    rcases le_total 0 θ with hp|hn
    · simpa only [abs_of_nonneg hp] using hs
    · simpa only [abs_of_nonpos hn,Real.cos_neg] using hs
  have ha : |θ| < Real.pi/2 := by
    apply lt_of_le_of_ne ((abs_le).2 hθ)
    intro h
    apply hc
    rw [h, Real.cos_pi_div_two]
  have hp : 0 < |θ| := by
    apply abs_pos.2
    intro hz
    exact ht (by simp [hz])
  have haInv := Real.arctan_tan (x := |θ|) (by linarith [Real.pi_pos]) ha
  rw [← haInv]
  exact residual_arctan_parameter H hH hE C hHi hMid hTiny _
    (Real.tan_pos_of_pos_of_lt_pi_div_two hp ha)

#print axioms disjoint_of_chart_residual_bounds

end OMA.S_oeis_a344388

namespace OMA.S_oeis_a344388

theorem tiny_chart_fold (H : ℝ → ℝ) (hH : Continuous H) (hE : Function.Even H)
    (t : ℝ) (ht : 0 < t) :
    gaussianResidual H (Real.arctan t) = A344388.SmallAngle.D H t := by
  rw [gaussianResidual_tan_chart_folded H hH hE _ (Real.cos_arctan_pos t).ne'
    (Real.sin_arctan_pos.2 ht).ne']
  dsimp only
  rw [Real.tan_arctan]
  simp only [A344388.SmallAngle.D, A344388.SmallAngle.q, A344388.SmallAngle.phi,
    A344388.SmallAngle.A, ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one,
    one_div, div_eq_inv_mul, sub_neg_eq_add]

#print axioms tiny_chart_fold

end OMA.S_oeis_a344388
namespace OMA.S_oeis_a344388
open A344388.HrBound

theorem tiny_witness_of_node_and_transfer (C U δ : ℝ) (hmargin : U + δ ≤ C)
    (hnode : (∫ v : ℝ, lowJoined witness (-31) v) -
      Real.log (Real.sqrt (1+(Real.exp (-31))^2)) -
      witness (Real.arctan (Real.exp (-31))) ≤ U)
    (htransfer : ∀ H : ℝ → ℝ, A344388.SmallAngle.Bounded H → A344388.SmallAngle.Lip H →
      ∀ t : ℝ, 0 < t → t ≤ Real.exp (-31) →
      |A344388.SmallAngle.D H t - A344388.SmallAngle.D H (Real.exp (-31))| ≤ δ) :
    ∀ t ∈ Ioc (0:ℝ) (Real.exp (-31)), gaussianResidual witness (Real.arctan t) ≤ C := by
  have hbound : A344388.SmallAngle.Bounded witness := by
    intro x hx
    rw [witness_pos x hx.1]
    exact hr_bounded x hx
  have hlip : A344388.SmallAngle.Lip witness := by
    intro x hx y hy
    rw [witness_pos x hx.1,witness_pos y hy.1]
    exact hr_lipschitz x y hx hy
  have hpos := Real.exp_pos (-31:ℝ)
  have hnodeD : A344388.SmallAngle.D witness (Real.exp (-31)) ≤ U := by
    rw [←tiny_chart_fold witness continuous_witness witness_even _ hpos]
    rw [gaussianResidual_low_log_chart witness continuous_witness witness_even _ (-31)
      (Real.cos_arctan_pos _).ne' (Real.sin_arctan_pos.2 hpos).ne' (Real.tan_arctan _)]
    exact hnode
  intro t ht
  rw [tiny_chart_fold witness continuous_witness witness_even t ht.1]
  have ht' := (abs_le.mp (htransfer witness hbound hlip t ht.1 ht.2)).2
  linarith

#print axioms tiny_witness_of_node_and_transfer
end OMA.S_oeis_a344388

namespace A344388.SmallAngle
theorem cutoff31_bound : Real.exp (-31) < 1 / 10000000000000 := by
  have hl : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow := pow_le_pow_left₀ (by norm_num) hl.le 31
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)

theorem transfer_bound_31 (H : ℝ → ℝ) (hH : Bounded H) (hL : Lip H)
    (t : ℝ) (ht : 0 < t) (hta : t ≤ Real.exp (-31)) :
    |D H t - D H (Real.exp (-31))| ≤ 1 / 1000000000 := by
  have hc := cutoff31_bound
  have h := compare_node hH hL ht hta (by linarith)
  rw [Real.log_exp, abs_of_neg (by norm_num : (-31 : ℝ) < 0)] at h
  linarith
#print axioms transfer_bound_31
end A344388.SmallAngle

namespace OMA.S_oeis_a344388
open A344388.HrBound Filter
open scoped Topology

theorem disjoint_of_explicit_chart_estimates
    (hHi : ∀ u ∈ Icc (0:ℝ) (1/16),
      (∫ v : ℝ, highJoined witness u v) - Real.log (Real.sqrt (1+u^2)) -
      witness (Real.pi/2-Real.arctan u) ≤ 5588262330844/100000000000000 + 23/1000000000)
    (hMid : ∀ s ∈ Icc (-31:ℝ) (Real.log 16),
      (∫ v : ℝ, lowJoined witness s v) - Real.log (Real.sqrt (1+(Real.exp s)^2)) -
      witness (Real.arctan (Real.exp s)) ≤ 5588262330844/100000000000000 + 24/1000000000) :
    ¬ (∃ ρ L : ℝ, 1 < ρ ∧ ρ ^ 3 = ρ ^ 2 + 1 ∧
      Tendsto (fun n : ℕ => Real.log (b n : ℝ) / ρ ^ n) atTop (𝓝 L) ∧
      ∃ column : ℕ → ℝ, (∀ k, IsColumnEntry (2 ^ (k + 5)) (column k)) ∧
        Tendsto column atTop (𝓝 (Real.exp L))) := by
  let C : ℝ := 5588262330844/100000000000000 + 25/1000000000
  have hC : C < 5588265/100000000 := by norm_num [C]
  apply disjoint_of_chart_residual_bounds C hC witness continuous_witness witness_even
  · intro u hu; have h := hHi u hu; dsimp [C]; linarith
  · intro s hs; have h := hMid s hs; dsimp [C]; linarith
  · refine tiny_witness_of_node_and_transfer C (5588262330844/100000000000000 + 24/1000000000)
      (1/1000000000) (by norm_num [C]) ?_ A344388.SmallAngle.transfer_bound_31
    exact hMid (-31) ⟨le_rfl, by
      have h : (0:ℝ) ≤ Real.log 16 := Real.log_nonneg (by norm_num)
      linarith⟩

#print axioms disjoint_of_explicit_chart_estimates
end OMA.S_oeis_a344388

namespace OMA.S_oeis_a344388
open A344388.HrBound MeasureTheory ProbabilityTheory Set

private theorem mvt_abs {f f' : ℝ → ℝ} {C : ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hb : ∀ x, |f' x| ≤ C)
    (x y : ℝ) : |f x-f y| ≤ C*|x-y| := by
  simpa only [Real.norm_eq_abs] using
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (hd z).hasDerivWithinAt) (fun z _ => by rw [Real.norm_eq_abs]; exact hb z)
      (mem_univ y) (mem_univ x)

private theorem arctan_abs (x y : ℝ) :
    |Real.arctan x-Real.arctan y| ≤ |x-y| := by
  simpa only [one_mul] using mvt_abs Real.hasDerivAt_arctan (C:=1)
    (fun z => by
      rw [abs_of_nonneg (show 0 ≤ 1/(1+z^2) by positivity)]
      exact (div_le_iff₀ (by positivity)).2 (by nlinarith [sq_nonneg z])) x y

private theorem logquad_abs (x y : ℝ) :
    |Real.log (1+x^2)/2-Real.log (1+y^2)/2| ≤ |x-y| := by
  have hd (z : ℝ) : HasDerivAt (fun x : ℝ => Real.log (1+x^2)/2) (z/(1+z^2)) z := by
    have h0 : HasDerivAt (fun x : ℝ => 1+x^2) (2*z) z := by
      simpa [id] using (((hasDerivAt_id z).pow 2).const_add 1)
    have h1 := (h0.log (by change (1+z^2:ℝ) ≠ 0; positivity)).div_const 2
    change HasDerivAt (fun x : ℝ => Real.log (1+x^2)/2) ((2*z)/(1+z^2)/2) z at h1
    rw [show (2*z)/(1+z^2)/2 = z/(1+z^2) by ring] at h1
    exact h1
  have hb (z : ℝ) : |z/(1+z^2)| ≤ 1 := by
    rw [abs_div,abs_of_pos (show 0 < 1+z^2 by positivity),div_le_iff₀ (by positivity)]
    nlinarith [sq_abs z,sq_nonneg (|z|-1)]
  simpa only [one_mul] using mvt_abs hd hb x y

private theorem highK_abs (x y : ℝ) :
    |highK witness x-highK witness y| ≤ 3*|x-y| := by
  have hnonneg (z : ℝ) := Real.arctan_nonneg.mpr (abs_nonneg z)
  have harg (z : ℝ) : Real.arctan |z| ∈ Icc (0:ℝ) (Real.pi/2) :=
    ⟨hnonneg z,(Real.arctan_lt_pi_div_two _).le⟩
  have hHR := hr_lipschitz _ _ (harg x) (harg y)
  have hA := (arctan_abs |x| |y|).trans (abs_abs_sub_abs_le_abs_sub x y)
  unfold highK
  rw [witness_pos _ (hnonneg _),witness_pos _ (hnonneg _)]
  rw [show Real.log (1+x^2)/2+hr (Real.arctan |x|)-
     (Real.log (1+y^2)/2+hr (Real.arctan |y|)) =
    (Real.log (1+x^2)/2-Real.log (1+y^2)/2)+(hr (Real.arctan |x|)-hr (Real.arctan |y|)) by ring]
  linarith [abs_add_le (Real.log (1+x^2)/2-Real.log (1+y^2)/2)
    (hr (Real.arctan |x|)-hr (Real.arctan |y|)),logquad_abs x y]

private theorem gaussian_abs_moment :
    Integrable (fun z : ℝ => |z|) (gaussianReal 0 1) ∧
    (∫ z : ℝ, |z| ∂gaussianReal 0 1) ≤ 1 := by
  have hi : Integrable (fun z : ℝ => z) (gaussianReal 0 1) := by
    exact (memLp_id_gaussianReal (μ:=0) (v:=1) 1).integrable (by norm_num)
  have hs : Integrable (fun z : ℝ => z^2) (gaussianReal 0 1) := by
    simpa only [Real.norm_eq_abs,sq_abs,id] using
      (memLp_id_gaussianReal (μ:=0) (v:=1) 2).integrable_norm_pow (by norm_num)
  have hsq : (∫ z : ℝ, z^2 ∂gaussianReal 0 1) = 1 := by
    have hx := variance_fun_id_gaussianReal (μ:=0) (v:=1)
    rw [variance_eq_integral measurable_id'.aemeasurable,integral_id_gaussianReal] at hx
    simpa only [sub_zero,NNReal.coe_one] using hx
  refine ⟨hi.abs,?_⟩
  have hb := integral_mono hi.abs ((integrable_const (1:ℝ)).add hs |>.div_const 2)
    (fun z => show |z| ≤ (1+z^2)/2 by nlinarith [sq_abs z,sq_nonneg (|z|-1)])
  change (∫ z : ℝ, |z| ∂gaussianReal 0 1) ≤
    (∫ z : ℝ, (1+z^2)/2 ∂gaussianReal 0 1) at hb
  rw [integral_div,integral_add (integrable_const _) hs,hsq] at hb
  simpa using hb

private theorem high_normal_integrable (u : ℝ) :
    Integrable (fun z : ℝ => highK witness (1+u*z)) (gaussianReal 0 1) := by
  let g : ℝ → ℝ := fun z => highK witness (1+u*z)
  have hG : Continuous g := by
    have h1 : Continuous (fun x : ℝ => Real.log (1+x^2)/2) :=
      (Continuous.log (by fun_prop) (fun _ => by positivity)).div_const _
    have h2 : Continuous (fun x : ℝ => witness (Real.arctan |x|)) :=
      continuous_witness.comp (Real.continuous_arctan.comp continuous_abs)
    exact (h1.add h2).comp (by fun_prop)
  change Integrable g (gaussianReal 0 1)
  apply Integrable.mono' ((gaussian_abs_moment.1.const_mul (3*|u|)).add
    (integrable_const (|highK witness 1|))) hG.aestronglyMeasurable
  filter_upwards with z
  have h := highK_abs (1+u*z) 1
  rw [show 1+u*z-1 = u*z by ring,abs_mul] at h
  dsimp [g]
  have ha := abs_add_le (highK witness (1+u*z)-highK witness 1) (highK witness 1)
  rw [sub_add_cancel] at ha
  rw [←mul_assoc] at h
  exact ha.trans (add_le_add h le_rfl)

private theorem high_int_to_normal (u : ℝ) :
    (∫ v : ℝ, highJoined witness u v) =
       ∫ z : ℝ, highK witness (1+u*z) ∂gaussianReal 0 1 := by
  let g : ℝ → ℝ := fun z => highK witness (1+u*z)
  have hg : Integrable g (gaussianReal 0 1) := high_normal_integrable u
  have hI : Integrable (fun x => gaussianPDFReal 0 1 x*g x) := by
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero] at hg
    have hpdf := (integrable_withDensity_iff_integrable_smul'
      (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)).1 hg
    simpa only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul] using hpdf
  change _ = ∫ z : ℝ, g z ∂gaussianReal 0 1
  rw [integral_gaussianReal_eq_integral_smul (f := g) one_ne_zero]
  simp only [smul_eq_mul]
  rw [integral_fold_volume _ hI, integral_exp_chart]
  apply integral_congr_ae
  filter_upwards with v
  simp only [highJoined,g, gaussianPDFReal, NNReal.coe_one,mul_one,sub_zero,neg_sq,one_div]
  rw [show 1+u*(-Real.exp v) = 1-u*Real.exp v by ring]
  ring

#print axioms highK_abs
#print axioms gaussian_abs_moment
#print axioms high_int_to_normal
end OMA.S_oeis_a344388

namespace OMA.S_oeis_a344388
open A344388.HrBound MeasureTheory ProbabilityTheory Set

noncomputable def highResidualMeasured (u : ℝ) :=
  (∫ v : ℝ, highJoined witness u v) - Real.log (Real.sqrt (1+u^2)) -
    witness (Real.pi/2-Real.arctan u)

theorem high_extend_lipschitz (u w : ℝ) (hu : 0 ≤ u) (hw : 0 ≤ w) :
    |highResidualMeasured u - highResidualMeasured w| ≤ 6*|u-w| := by
  have hI (u : ℝ) := high_normal_integrable u
  have hdiff (z : ℝ) :
      |highK witness (1+u*z)-highK witness (1+w*z)| ≤ (3*|u-w|)*|z| := by
    have h := highK_abs (1+u*z) (1+w*z)
    rwa [show 1+u*z-(1+w*z) = (u-w)*z by ring,abs_mul,←mul_assoc] at h
  have hB := integral_mono ((hI u).sub (hI w)).abs
    (gaussian_abs_moment.1.const_mul (3*|u-w|)) hdiff
  rw [integral_const_mul] at hB
  have hA := mul_le_mul_of_nonneg_left gaussian_abs_moment.2 (show 0 ≤ 3*|u-w| by positivity)
  have hi : |(∫ z : ℝ, highK witness (1+u*z) ∂gaussianReal 0 1) -
            (∫ z : ℝ, highK witness (1+w*z) ∂gaussianReal 0 1)| ≤ 3*|u-w| := by
    rw [←integral_sub (hI u) (hI w), ←Real.norm_eq_abs]
    simpa only [Real.norm_eq_abs,mul_one] using
      (norm_integral_le_integral_norm (f:=fun z : ℝ => highK witness (1+u*z)-highK witness (1+w*z))
        (μ:=gaussianReal 0 1)).trans (hB.trans hA)
  have hb := logquad_abs u w
  have hc (x : ℝ) (h : 0 ≤ x) : Real.pi/2-Real.arctan x ∈ Icc (0:ℝ) (Real.pi/2) := by
    constructor
    · linarith [Real.arctan_lt_pi_div_two x]
    · linarith [Real.arctan_nonneg.mpr h]
  have hh := hr_lipschitz _ _ (hc u hu) (hc w hw)
  have he : |(Real.pi/2-Real.arctan u)-(Real.pi/2-Real.arctan w)|=|Real.arctan u-Real.arctan w| := by
    rw [show (Real.pi/2-Real.arctan u)-(Real.pi/2-Real.arctan w) =
      -(Real.arctan u-Real.arctan w) by ring,abs_neg]
  rw [he] at hh
  have hh' := hh.trans (mul_le_mul_of_nonneg_left (arctan_abs u w) (by norm_num : (0:ℝ)≤2))
  unfold highResidualMeasured
  rw [high_int_to_normal,high_int_to_normal, Real.log_sqrt (by positivity),Real.log_sqrt (by positivity),
    witness_pos _ (hc u hu).1,witness_pos _ (hc w hw).1]
  have tes (a b c d e f : ℝ) : |(a-b-c)-(d-e-f)| ≤ |a-d|+|b-e|+|c-f| := by
    rw [show (a-b-c)-(d-e-f)=(a-d)-(b-e)-(c-f) by ring]
    exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  linarith [tes (∫ z : ℝ, highK witness (1+u*z) ∂gaussianReal 0 1)
    (Real.log (1+u^2)/2) (hr (Real.pi/2-Real.arctan u))
    (∫ z : ℝ, highK witness (1+w*z) ∂gaussianReal 0 1)
    (Real.log (1+w^2)/2) (hr (Real.pi/2-Real.arctan w))]

#print axioms high_extend_lipschitz
end OMA.S_oeis_a344388

namespace OMA.S_oeis_a344388
open A344388.HrBound Set

theorem high_extend_finest_mesh
    (hcert : ∀ u ∈ Icc (Real.exp (-31)) (1/16),
      highResidualMeasured u ≤ 5588262330844/100000000000000 + 22/1000000000) :
    ∀ u ∈ Icc (0:ℝ) (1/16),
      highResidualMeasured u ≤ 5588262330844/100000000000000 + 23/1000000000 := by
  intro u hu
  by_cases h : Real.exp (-31) ≤ u
  · have hh := hcert u ⟨h,hu.2⟩
    linarith
  · have hc := A344388.SmallAngle.cutoff31_bound
    have hp := Real.exp_pos (-31:ℝ)
    have hy := hcert (Real.exp (-31)) ⟨le_rfl, by linarith⟩
    have hx := high_extend_lipschitz u (Real.exp (-31)) hu.1 hp.le
    rw [abs_of_nonpos (show u-Real.exp (-31)≤0 by linarith [lt_of_not_ge h]),abs_le] at hx
    linarith [hu.1,hx.2]

#print axioms high_extend_finest_mesh
end OMA.S_oeis_a344388

namespace OMA.S_oeis_a344388
open A344388.HrBound MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
private theorem highK_witness_signed (x : ℝ) :
    highK witness x = Real.log (1+x^2)/2 + witness (Real.arctan x) := by
  unfold highK
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos (le_of_not_ge hx), Real.arctan_neg, witness_even]

/-- Glue the high-chart result in the native Gaussian convention to the low
certificate; chart coverage and the tiny endpoint are supplied by the bridge. -/
theorem refute_from_native_high_and_low
    (hHi : ∀ u : ℝ, 0 ≤ u → u ≤ 1/16 →
      (∫ z : ℝ, (Real.log (1+(1+u*z)^2)/2 +
        witness (Real.arctan (1+u*z))) ∂gaussianReal 0 1) -
      Real.log (1+u^2)/2 - hr (Real.pi/2 - Real.arctan u) ≤ 0.05588264530844)
    (hLow : ∀ s ∈ Icc (-31:ℝ) (Real.log 16),
      (∫ v : ℝ, lowJoined witness s v) - Real.log (Real.sqrt (1+(Real.exp s)^2)) -
      witness (Real.arctan (Real.exp s)) ≤ 5588262330844/100000000000000 + 24/1000000000) :
    ¬ (∃ ρ L : ℝ, 1 < ρ ∧ ρ ^ 3 = ρ ^ 2 + 1 ∧
      Tendsto (fun n : ℕ => Real.log (b n : ℝ) / ρ ^ n) atTop (𝓝 L) ∧
      ∃ column : ℕ → ℝ, (∀ k, IsColumnEntry (2 ^ (k + 5)) (column k)) ∧
        Tendsto column atTop (𝓝 (Real.exp L))) := by
  apply disjoint_of_explicit_chart_estimates _ hLow
  intro u hu
  have hθ : 0 ≤ Real.pi/2 - Real.arctan u := by
    linarith [Real.arctan_lt_pi_div_two u]
  rw [high_int_to_normal, Real.log_sqrt (by positivity : 0 ≤ 1+u^2), witness_pos _ hθ]
  simp only [highK_witness_signed]
  linarith only [hHi u hu.1 hu.2]
#print axioms refute_from_native_high_and_low
end OMA.S_oeis_a344388

end


section

-- HighDefs.lean
section
namespace A344388.HighMoment
noncomputable section
open Real Finset

structure Rep (f : ℝ → ℝ) (a : ℕ → ℝ) (r M : ℝ) : Prop where
  summ : Summable (fun n => |a n| * r^n)
  bound : (∑' n, |a n| * r^n) ≤ M
  eval : ∀ x : ℝ, |x| < r → HasSum (fun n => a n * x^n) (f x)

def sConst (c : ℝ) (n : ℕ) := if n = 0 then c else 0
def sMul (a b : ℕ → ℝ) (n : ℕ) := ∑ j ∈ range (n+1), a j * b (n-j)
def sCl (a : ℕ → ℝ) : List ℤ → (ℕ → ℝ) × (ℕ → ℝ)
  | [] => (0,0)
  | k::ks => let z := sCl a ks
             ((fun n => sConst ((k:ℝ)/10^16) n + 2 * sMul a z.1 n - z.2 n),z.1)

def sPoly (a : ℕ → ℝ) (ks : List ℤ) (n : ℕ) :=
  sMul a (sCl a ks).1 n - (sCl a ks).2 n

def A : ℕ → ℝ
  | 0 => 1/2
  | 1 => -(1/2)
  | n+2 => -A (n+1) - A n / 2

def centerV : ℕ → ℝ
  | 0 => 0
  | n+1 => (4 / π) * A n / ((n:ℝ)+1)

def centerL : ℕ → ℝ
  | 0 => log 2 / 2
  | n+1 => (A n + (if n=0 then 0 else A (n-1))) / ((n:ℝ)+1)

end
end A344388.HighMoment
end

-- HighBox.lean
section
namespace A344388.HighMoment.Finite
open Real Finset
set_option maxHeartbeats 800000

/-- A centre and a symmetric error, in units of 10^(-60). -/
structure Box where
  c : ℤ
  e : ℤ

def S : ℤ := 10^60

def Enc (b : Box) (x : ℝ) := |x * (S:ℝ) - b.c| ≤ (b.e:ℝ)

def pt (k : ℤ) : Box := ⟨k*S, 0⟩
def plus (a b : Box) : Box := ⟨a.c+b.c,a.e+b.e⟩
def opp (a : Box) : Box := ⟨-a.c,a.e⟩
def times (a : Box) (k : ℕ) : Box := ⟨a.c*k,a.e*k⟩
def byNat (a : Box) (d : ℕ) : Box := ⟨a.c/d,a.e/d+2⟩
def prod (a b : Box) : Box :=
  byNat ⟨a.c*b.c, a.c.natAbs*b.e + a.e*(b.c.natAbs+b.e)⟩ (10^60)

def isum (f : ℕ → Box) : ℕ → Box
  | 0 => pt 0
  | n+1 => plus (isum f n) (f n)

def seed : Box := ⟨12732395447351626861 * 10^41,10^41⟩
def logSeed : Box := ⟨693147180 * 10^51,10^51⟩

theorem S_pos : (0:ℝ) < S := by norm_num [S]
variable {a b : Box} {x y : ℝ}

theorem enc_pt (k : ℤ) : Enc (pt k) (k:ℝ) := by simp [Enc,pt]
theorem enc_zero : Enc (pt 0) 0 := by simpa using enc_pt 0
theorem enc_one : Enc (pt 1) 1 := by simpa using enc_pt 1

theorem Enc.add (ha : Enc a x) (hb : Enc b y) : Enc (plus a b) (x+y) := by
  simp only [Enc,plus,Int.cast_add,add_mul] at *
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

theorem Enc.neg (ha : Enc a x) : Enc (opp a) (-x) := by
  simpa only [Enc,opp,Int.cast_neg,neg_mul,neg_sub_neg,abs_sub_comm] using
    (show |(a.c:ℝ)-x*(S:ℝ)| ≤ a.e from (abs_sub_comm _ _).le.trans ha)

theorem Enc.scale (ha : Enc a x) (k : ℕ) : Enc (times a k) (x*k) := by
  simp only [Enc,times,Int.cast_mul,Int.cast_natCast]
  rw [mul_right_comm x, ← sub_mul, abs_mul, abs_of_nonneg (show 0 ≤ (k:ℝ) by positivity)]
  exact mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg k)

private theorem round_err (z : ℤ) (d : ℕ) (hd : 0 < d) :
    |(z:ℝ) - ((z / (d:ℤ) : ℤ) : ℝ) * (d:ℝ)| ≤ d := by
  have hd' : (0:ℤ) < d := by exact_mod_cast hd
  have ht : 0 ≤ z - (z / (d:ℤ)) * (d:ℤ) ∧ z - (z / (d:ℤ)) * (d:ℤ) ≤ (d:ℤ) := by
    rw [mul_comm (z / (d:ℤ)), ← Int.emod_def]
    exact ⟨Int.emod_nonneg z hd'.ne', (Int.emod_lt_of_pos z hd').le⟩
  have h₁ : (0:ℝ) ≤ (z:ℝ) - ((z / (d:ℤ) : ℤ) : ℝ) * d := by exact_mod_cast ht.1
  rw [abs_of_nonneg h₁]
  exact_mod_cast ht.2

private theorem rounded (a : Box) (v : ℝ) (d : ℕ) (hd : 0 < d)
    (h : |v - (a.c:ℝ)| ≤ a.e) :
    |v / d - ((byNat a d).c:ℝ)| ≤ (byNat a d).e := by
  have hd' : (0:ℝ) < d := by positivity
  simp only [byNat, Int.cast_add, Int.cast_ofNat]
  rw [div_sub' hd'.ne', abs_div, abs_of_pos hd', div_le_iff₀ hd']
  have h₁ := (abs_sub_le v (a.c:ℝ) (((a.c / (d:ℤ) : ℤ):ℝ)*d)).trans
    (add_le_add h (round_err a.c d hd))
  rw [mul_comm ((a.c / (d:ℤ) : ℤ):ℝ) (d:ℝ)] at h₁
  linarith [(abs_le.mp (round_err a.e d hd)).2]

theorem Enc.div (ha : Enc a x) {d : ℕ} (hd : 0 < d) : Enc (byNat a d) (x / d) := by
  unfold Enc
  rw [div_mul_eq_mul_div]
  exact rounded a _ d hd ha

theorem Enc.mul (ha : Enc a x) (hb : Enc b y) : Enc (prod a b) (x*y) := by
  let z : Box := ⟨a.c*b.c, a.c.natAbs*b.e + a.e*(b.c.natAbs+b.e)⟩
  have h₀ : 0 ≤ (a.e:ℝ) := (abs_nonneg _).trans ha
  have h₁ : |y*(S:ℝ)| ≤ |(b.c:ℝ)| + b.e := by
    have h := abs_add_le (y*(S:ℝ)-(b.c:ℝ)) (b.c:ℝ)
    rw [sub_add_cancel] at h
    exact h.trans (by unfold Enc at hb; linarith)
  have h₂ : |(x*(S:ℝ))*(y*(S:ℝ)) - (z.c:ℝ)| ≤ (z.e:ℝ) := by
    simp only [z,Int.cast_mul,Int.cast_add,Nat.cast_natAbs,Int.cast_abs]
    rw [show (x*(S:ℝ))*(y*(S:ℝ)) - (a.c:ℝ)*b.c =
      (a.c:ℝ)*(y*S-b.c)+(x*S-a.c)*(y*S) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
      (mul_le_mul ha h₁ (abs_nonneg _) h₀)
  have h := rounded z _ (10^60) (by norm_num) h₂
  have he : x * (S:ℝ) * (y*S) / ((10^60 : ℕ):ℝ) = x*y*S := by
    norm_num [S]
    <;> ring
  rw [he] at h
  exact h

theorem enc_sum {f : ℕ → Box} {g : ℕ → ℝ} (N : ℕ)
    (h : ∀ j < N, Enc (f j) (g j)) : Enc (isum f N) (∑ j ∈ range N, g j) := by
  induction N with
  | zero => simpa [isum] using enc_zero
  | succ n ih =>
    rw [isum, sum_range_succ]
    exact (ih (fun j hj => h j (by omega))).add (h n (by omega))

theorem enc_seed : Enc seed (4/π) := by
  norm_num [Enc,seed,S,abs_le]
  constructor <;> field_simp [Real.pi_pos] <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20]

theorem enc_log : Enc logSeed (Real.log 2) := by
  norm_num [Enc,logSeed,S,abs_le]
  constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9]

end A344388.HighMoment.Finite
end

-- HighBase.lean
section
namespace A344388.HighMoment

open Real
noncomputable section

def baseV : ℕ → ℝ
  | 0 => 1
  | n + 1 => if n % 2 = 0 then -(4 / π) * (-1 : ℝ) ^ (n / 2) / ((n : ℝ) + 1) else 0

def baseL : ℕ → ℝ
  | 0 => 0
  | n + 1 => if n % 2 = 1 then (-1 : ℝ) ^ (n / 2) / ((n : ℝ) + 1) else 0

private theorem abs_baseV_succ (n : ℕ) : |baseV (n + 1)| ≤ 4 / π := by
  have hC : (0 : ℝ) ≤ 4 / π := div_nonneg (by norm_num) Real.pi_pos.le
  simp only [baseV]
  split_ifs
  · simp only [abs_div, abs_mul, abs_neg, abs_of_nonneg hC, abs_pow, abs_one, one_pow,
      mul_one, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    exact div_le_self hC (by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity])
  · simpa using hC

private theorem abs_baseL_succ (n : ℕ) : |baseL (n + 1)| ≤ 1 := by
  simp only [baseL]
  split_ifs
  · simp only [abs_div, abs_neg, abs_pow, abs_one, one_pow,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    exact div_le_self zero_le_one (by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity])
  · norm_num

/-- Estimate the coefficient mass at radius 1/3 from a uniform bound on positive degrees. -/
private theorem base_mass (a : ℕ → ℝ) {C : ℝ} (h : ∀ n : ℕ, |a (n + 1)| ≤ C) :
    Summable (fun n => |a n| * (1 / 3 : ℝ) ^ n) ∧
    (∑' n, |a n| * (1 / 3 : ℝ) ^ n) ≤ |a 0| + C / 2 := by
  have hg := (hasSum_geometric_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num)
    (by norm_num)).mul_left (C / 3)
  have hm : HasSum (fun n : ℕ => C * (1 / 3 : ℝ) ^ (n + 1)) (C / 2) := by
    have he : C / 3 * (1 - 1 / 3)⁻¹ = C / 2 := by
      rw [show ((1 : ℝ) - 1 / 3)⁻¹ = 3 / 2 by norm_num]
      ring
    rw [← he]
    apply hg.congr_fun
    intro n
    rw [pow_succ]
    ring
  have hb (n : ℕ) : |a (n + 1)| * (1 / 3 : ℝ) ^ (n + 1) ≤
      C * (1 / 3 : ℝ) ^ (n + 1) :=
    mul_le_mul_of_nonneg_right (h n) (by positivity)
  have hs : Summable (fun n : ℕ => |a (n + 1)| * (1 / 3 : ℝ) ^ (n + 1)) :=
    hm.summable.of_nonneg_of_le (fun _ => by positivity) hb
  have hfull := (hasSum_nat_add_iff (f := fun n : ℕ => |a n| * (1 / 3 : ℝ) ^ n) 1).1
    hs.hasSum
  refine ⟨hfull.summable, ?_⟩
  rw [hfull.tsum_eq]
  simp only [Finset.sum_range_one, pow_zero, mul_one]
  linarith [hasSum_le hb hs.hasSum hm]

private theorem baseV_eval {x : ℝ} (hx : |x| < 1 / 3) :
    HasSum (fun n => baseV n * x ^ n) (4 * (π / 2 - arctan x) / π - 1) := by
  have hx1 : ‖x‖ < 1 := by rw [Real.norm_eq_abs]; linarith
  let ix : ℕ → ℕ := fun n => 2 * n
  have hi : Function.Injective ix := by
    intro m n h
    change 2 * m = 2 * n at h
    omega
  have hz (n : ℕ) (hn : n ∉ Set.range ix) : baseV (n + 1) * x ^ (n + 1) = 0 := by
    have ho : n % 2 ≠ 0 := by
      intro h
      exact hn ⟨n / 2, by change 2 * (n / 2) = n; omega⟩
    simp [baseV, ho]
  have ht : HasSum (fun n : ℕ => baseV (n + 1) * x ^ (n + 1)) (-(4 / π) * arctan x) := by
    rw [← hi.hasSum_iff hz]
    apply ((Real.hasSum_arctan hx1).mul_left (-(4 / π))).congr_fun
    intro n
    change baseV (2 * n + 1) * x ^ (2 * n + 1) =
      -(4 / π) * ((-1 : ℝ) ^ n * x ^ (2 * n + 1) / ↑(2 * n + 1))
    rw [baseV, if_pos (by omega : (2 * n) % 2 = 0),
      show (2 * n) / 2 = n by omega, Nat.cast_add, Nat.cast_one]
    ring
  have hf := (hasSum_nat_add_iff (f := fun n : ℕ => baseV n * x ^ n) 1).1 ht
  rw [show 4 * (π / 2 - arctan x) / π - 1 = -(4 / π) * arctan x + 1 by
    field_simp [Real.pi_ne_zero] <;> ring]
  simpa only [Finset.sum_range_one, baseV, pow_zero, mul_one] using hf

private theorem baseL_eval {x : ℝ} (hx : |x| < 1 / 3) :
    HasSum (fun n => baseL n * x ^ n) (log (√(1 + x ^ 2))) := by
  have hx1 : |x| < 1 := lt_trans hx (by norm_num)
  have hx2' : |x| ^ 2 < 1 := pow_lt_one₀ (abs_nonneg x) hx1 (by decide)
  have hx2 : |-(x ^ 2)| < 1 := by rwa [abs_neg, abs_pow]
  let ix : ℕ → ℕ := fun n => 2 * n + 1
  have hi : Function.Injective ix := by
    intro m n h
    change 2 * m + 1 = 2 * n + 1 at h
    omega
  have hz (n : ℕ) (hn : n ∉ Set.range ix) : baseL (n + 1) * x ^ (n + 1) = 0 := by
    have ho : n % 2 ≠ 1 := by
      intro h
      exact hn ⟨n / 2, by change 2 * (n / 2) + 1 = n; omega⟩
    simp [baseL, ho]
  have ht : HasSum (fun n : ℕ => baseL (n + 1) * x ^ (n + 1)) (log (1 + x ^ 2) / 2) := by
    rw [← hi.hasSum_iff hz]
    rw [show log (1 + x ^ 2) / 2 = (-1 / 2 : ℝ) * -log (1 - -(x ^ 2)) by
      rw [sub_neg_eq_add]; ring]
    apply ((Real.hasSum_pow_div_log_of_abs_lt_one hx2).mul_left (-1 / 2 : ℝ)).congr_fun
    intro n
    change baseL ((2 * n + 1) + 1) * x ^ ((2 * n + 1) + 1) =
      (-1 / 2 : ℝ) * ((-(x ^ 2)) ^ (n + 1) / ((n : ℝ) + 1))
    rw [baseL, if_pos (by omega : (2 * n + 1) % 2 = 1),
      show (2 * n + 1) / 2 = n by omega, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one, neg_pow (x ^ 2) (n + 1), ← pow_mul, pow_succ (-1 : ℝ) n,
      show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
    field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
    ring
  have hf := (hasSum_nat_add_iff (f := fun n : ℕ => baseL n * x ^ n) 1).1 ht
  simpa only [Finset.sum_range_one, baseL, zero_mul, add_zero, log_sqrt (show 0 ≤ 1 + x ^ 2 by positivity)] using hf

theorem baseV_rep :
    Rep (fun u => 4 * (π / 2 - arctan u) / π - 1) baseV (1 / 3) (17 / 10) := by
  obtain ⟨hs, hb⟩ := base_mass baseV abs_baseV_succ
  refine ⟨hs, hb.trans ?_, fun _ hx => baseV_eval hx⟩
  have hc : (4 / π : ℝ) / 2 ≤ 2 / 3 := by
    rw [show (4 / π : ℝ) / 2 = 2 / π by ring]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_three.le
  simp only [baseV, abs_one]
  linarith

theorem baseL_rep :
    Rep (fun u => log (√(1 + u ^ 2))) baseL (1 / 3) 4 := by
  obtain ⟨hs, hb⟩ := base_mass baseL abs_baseL_succ
  refine ⟨hs, hb.trans ?_, fun _ hx => baseL_eval hx⟩
  norm_num [baseL]

#print axioms baseV_rep
#print axioms baseL_rep

end
end A344388.HighMoment
end

-- GaussianMoments.lean
section
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace A344388.GaussMoment

noncomputable def p (x : ℝ) := gaussianPDFReal 0 1 x

private theorem p_formula (x : ℝ) : p x = (√(2*π))⁻¹ * rexp (-x^2/2) := by
  simp [p,gaussianPDFReal]

private theorem p_deriv (x : ℝ) : HasDerivAt p (-x*p x) x := by
  have hq : HasDerivAt (fun y : ℝ => -y^2/2) (-x) x := by
    have h2 : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
      simpa [id] using (hasDerivAt_id x).fun_pow 2
    have hh := h2.neg.div_const 2
    rw [show -(2*x)/2 = -x by ring] at hh
    exact hh
  have h := hq.exp.const_mul (√(2*π))⁻¹
  rw [show p = (fun y : ℝ => (√(2*π))⁻¹ * rexp (-y^2/2)) from funext p_formula]
  rw [show -x*((√(2*π))⁻¹ * rexp (-x^2/2)) =
    (√(2*π))⁻¹ * (rexp (-x^2/2) * -x) by ring]
  exact h

private theorem normPow_integrable (n : ℕ) :
    Integrable (fun z : ℝ => z^n) (gaussianReal 0 1) := by
  have hm : MemLp id (n : ℝ≥0∞) (gaussianReal 0 1) := by
    rw [← ENNReal.coe_natCast]; exact memLp_id_gaussianReal (μ:=0) (v:=1) (n : ℝ≥0)
  apply Integrable.mono' hm.integrable_norm_pow' (by fun_prop)
  filter_upwards with z
  simp [Real.norm_eq_abs]

private theorem volumetric_integrable (n : ℕ) :
    Integrable (fun z : ℝ => p z*z^n) := by
  have hi := normPow_integrable n
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero] at hi
  have h := (integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)).1 hi
  simpa only [p,gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),smul_eq_mul] using h

noncomputable def mom (n : ℕ) := ∫ z : ℝ, z^n ∂gaussianReal 0 1

theorem mom_zero : mom 0 = 1 := by simp [mom]
theorem mom_one : mom 1 = 0 := by simp [mom]

theorem mom_rec (n : ℕ) : mom (n+2) = (n+1:ℝ)*mom n := by
  let f := fun x : ℝ => x^(n+1)*p x
  let g := fun x : ℝ => (n+1:ℝ)*(p x*x^n)-p x*x^(n+2)
  have hd (x : ℝ) : HasDerivAt f (g x) x := by
    have h1 : HasDerivAt (fun y : ℝ => y^(n+1)) ((n+1:ℝ)*x^n) x := by
      simpa [id] using ((hasDerivAt_id x).fun_pow (n+1))
    have h := h1.mul (p_deriv x)
    have he : (n+1:ℝ)*x^n*p x+x^(n+1)*(-x*p x) = g x := by
      simp only [g,pow_succ]; ring
    change HasDerivAt f ((n+1:ℝ)*x^n*p x+x^(n+1)*(-x*p x)) x at h
    rwa [he] at h
  have hg : Integrable g := (volumetric_integrable n |>.const_mul _).sub
    (volumetric_integrable (n+2))
  have hf : Integrable f := by simpa only [f,mul_comm] using volumetric_integrable (n+1)
  have hi := integral_eq_zero_of_hasDerivAt_of_integrable hd hg hf
  change (∫ z : ℝ, (n+1:ℝ)*(p z*z^n)-p z*z^(n+2)) = 0 at hi
  rw [integral_sub ((volumetric_integrable n).const_mul _) (volumetric_integrable (n+2)),
    integral_const_mul] at hi
  have hm (m:ℕ) : mom m = ∫ x : ℝ, p x*x^m := by
    unfold mom
    rw [integral_gaussianReal_eq_integral_smul (v:=1) one_ne_zero]
    rfl
  rw [hm,hm]
  linarith

#print axioms mom_rec
end A344388.GaussMoment
end

-- HighInputs.lean
section
namespace A344388.HighMoment.Finite

open Real

private def aPair : ℕ → Box × Box
  | 0 =>
      let half := byNat (pt 1) 2
      (half, opp half)
  | n + 1 =>
      let z := aPair n
      (z.2, plus (opp z.2) (opp (byNat z.1 2)))

private theorem enc_aPair (n : ℕ) : Enc (aPair n).1 (A n) ∧ Enc (aPair n).2 (A (n + 1)) := by
  induction n with
  | zero =>
      have hh := enc_one.div (show 0 < (2 : ℕ) by decide)
      exact ⟨hh, hh.neg⟩
  | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hd := ih.1.div (show 0 < (2 : ℕ) by decide)
      change Enc (plus (opp (aPair n).2) (opp (byNat (aPair n).1 2))) (-A (n + 1) - A n / 2)
      simpa only [Nat.cast_ofNat, sub_eq_add_neg] using ih.2.neg.add hd.neg

/-- Interval coefficients for the centred arctangent. -/
def iv : ℕ → Box
  | 0 => pt 0
  | n + 1 => byNat (prod seed (aPair n).1) (n + 1)

/-- Interval coefficients for the centred logarithm. -/
def il : ℕ → Box
  | 0 => byNat logSeed 2
  | 1 => (aPair 0).1
  | n + 2 =>
      let z := aPair n
      byNat (plus z.2 z.1) (n + 2)

private def signed (b : Box) (n : ℕ) : Box := if n % 2 = 0 then b else opp b

private theorem enc_signed {b : Box} {x : ℝ} (h : Enc b x) (n : ℕ) :
    Enc (signed b n) (x * (-1 : ℝ) ^ n) := by
  unfold signed
  split_ifs with hp
  · have he : Even n := ⟨n / 2, by omega⟩
    simpa only [he.neg_one_pow, mul_one] using h
  · have ho : Odd n := ⟨n / 2, by omega⟩
    simpa only [ho.neg_one_pow, mul_neg_one] using h.neg

/-- Interval coefficients for the baseline arctangent. -/
def bv : ℕ → Box
  | 0 => pt 1
  | n + 1 =>
      if n % 2 = 0 then byNat (signed (opp seed) (n / 2)) (n + 1) else pt 0

/-- Interval coefficients for the baseline logarithm. -/
def bl : ℕ → Box
  | 0 => pt 0
  | n + 1 =>
      if n % 2 = 1 then byNat (signed (pt 1) (n / 2)) (n + 1) else pt 0

theorem enc_iv (n : ℕ) : Enc (iv n) (centerV n) := by
  cases n with
  | zero => exact enc_zero
  | succ n =>
      simpa only [iv, centerV, Nat.cast_succ, Nat.cast_add, Nat.cast_one] using
        (enc_seed.mul (enc_aPair n).1).div (Nat.succ_pos n)

theorem enc_il : ∀ n : ℕ, Enc (il n) (centerL n)
  | 0 => by
      simpa only [il, centerL, Nat.cast_ofNat] using
        enc_log.div (show 0 < (2 : ℕ) by decide)
  | 1 => by simpa [il, centerL] using (enc_aPair 0).1
  | n + 2 => by
      have ha := enc_aPair n
      have h := (ha.2.add ha.1).div (Nat.succ_pos (n + 1))
      rw [Nat.cast_succ] at h
      simpa [il, centerL] using h

theorem enc_bv (n : ℕ) : Enc (bv n) (baseV n) := by
  cases n with
  | zero => exact enc_one
  | succ n =>
      by_cases hp : n % 2 = 0
      · simpa only [bv, baseV, hp, if_true, Nat.cast_succ, Nat.cast_add, Nat.cast_one] using
          (enc_signed enc_seed.neg (n / 2)).div (Nat.succ_pos n)
      · simpa only [bv, baseV, hp, if_false] using enc_zero

theorem enc_bl (n : ℕ) : Enc (bl n) (baseL n) := by
  cases n with
  | zero => exact enc_zero
  | succ n =>
      by_cases hp : n % 2 = 1
      · simpa only [bl, baseL, hp, if_true, Nat.cast_succ, Nat.cast_add, Nat.cast_one, one_mul] using
          (enc_signed enc_one (n / 2)).div (Nat.succ_pos n)
      · simpa only [bl, baseL, hp, if_false] using enc_zero

/-- The exact integer moments of the standard Gaussian. -/
def gm : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | n + 2 => (n + 1) * gm n

theorem gm_eq : ∀ n : ℕ, (gm n : ℝ) = GaussMoment.mom n
  | 0 => by simp only [gm, Nat.cast_one, GaussMoment.mom_zero]
  | 1 => by simp only [gm, Nat.cast_zero, GaussMoment.mom_one]
  | n + 2 => by
      rw [gm, Nat.cast_mul, Nat.cast_add, Nat.cast_one, gm_eq n, GaussMoment.mom_rec]

#print axioms enc_iv
#print axioms enc_il
#print axioms enc_bv
#print axioms enc_bl
#print axioms gm_eq

end A344388.HighMoment.Finite
end

-- HighCl.lean
section
namespace A344388.HighMoment.Finite
open Finset
set_option maxHeartbeats 600000

/-- Tabulate each row so that the kernel can share the entries of the previous row. -/
def row (f : ℕ → Box) : ℕ → Box :=
  let t := (List.range 48).map f
  fun j => t[j]?.getD (pt 0)

theorem row_at (f : ℕ → Box) {j : ℕ} (hj : j < 48) : row f j = f j := by
  simp [row, hj]

def conv (a b : ℕ → Box) (n : ℕ) : Box := isum (fun j => prod (a j) (b (n-j))) (n+1)
def con (k : ℤ) (n : ℕ) : Box := if n = 0 then byNat (pt k) (10^16) else pt 0
def step (a b c : ℕ → Box) (k : ℤ) (n : ℕ) :=
  plus (plus (con k n) (times (conv a b n) 2)) (opp (c n))

def icl (a : ℕ → Box) : List ℤ → (ℕ → Box) × (ℕ → Box)
  | [] => (fun _ => pt 0, fun _ => pt 0)
  | k :: ks =>
    let z := icl a ks
    (row (step a z.1 z.2 k), z.1)

def ipoly (a : ℕ → Box) (ks : List ℤ) : ℕ → Box :=
  let z := icl (row a) ks
  row (fun n => plus (conv (row a) z.1 n) (opp (z.2 n)))

def Fits (a : ℕ → Box) (x : ℕ → ℝ) := ∀ n, n < 48 → Enc (a n) (x n)
variable {a b : ℕ → Box} {x y : ℕ → ℝ}

theorem Fits.row (ha : Fits a x) : Fits (Finite.row a) x := by
  intro n hn
  rw [row_at _ hn]
  exact ha n hn

theorem Fits.conv (ha : Fits a x) (hb : Fits b y) : Fits (Finite.conv a b) (sMul x y) := by
  intro n hn
  unfold Finite.conv sMul
  refine enc_sum _ ?_
  intro j hj
  exact (ha j (by omega)).mul (hb _ (by omega))

theorem enc_con (k : ℤ) (n : ℕ) : Enc (con k n) (sConst ((k:ℝ)/10^16) n) := by
  unfold con sConst
  split
  · have h := (enc_pt k).div (d := 10^16) (by norm_num)
    norm_num at h ⊢
    exact h
  · exact enc_zero

theorem icl_sound (ha : Fits a x) (ks : List ℤ) :
    Fits (icl a ks).1 (sCl x ks).1 ∧ Fits (icl a ks).2 (sCl x ks).2 := by
  induction ks with
  | nil => exact ⟨fun _ _ => enc_zero, fun _ _ => enc_zero⟩
  | cons k ks ih =>
    constructor
    · change Fits (row (step a (icl a ks).1 (icl a ks).2 k)) _
      apply Fits.row
      intro n hn
      have hh := ((ha.conv ih.1) n hn).scale 2
      rw [Nat.cast_ofNat, mul_comm _ (2:ℝ)] at hh
      exact ((enc_con k n).add hh).add (ih.2 n hn).neg
    · exact ih.1

theorem ipoly_sound (ha : Fits a x) (ks : List ℤ) : Fits (ipoly a ks) (sPoly x ks) := by
  obtain ⟨hb,hc⟩ := icl_sound ha.row ks
  apply Fits.row
  intro n hn
  exact ((ha.row.conv hb) n hn).add (hc n hn).neg

end A344388.HighMoment.Finite
end

-- BernsteinUpper.lean
section
open Finset Polynomial
open scoped BigOperators Polynomial

namespace A344388.MomentBernstein

theorem eval_basis (n i : ℕ) (x : ℝ) :
    (bernsteinPolynomial ℝ n i).eval x = (n.choose i : ℝ)*x^i*(1-x)^(n-i) := by
  simp [bernsteinPolynomial, Polynomial.eval_natCast]

theorem eval_nonnegative (n i : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ (bernsteinPolynomial ℝ n i).eval x := by
  rw [eval_basis]
  positivity

theorem sum_eval (n : ℕ) (x : ℝ) :
    (∑ i ∈ range (n+1), (bernsteinPolynomial ℝ n i).eval x) = 1 := by
  simpa only [Polynomial.eval_finset_sum, Polynomial.eval_one] using
    congrArg (Polynomial.eval x) (bernsteinPolynomial.sum ℝ n)

theorem upper_of_bernstein (P : ℝ[X]) (n : ℕ) (c : ℕ → ℝ) (B : ℝ)
    (hP : P = ∑ i ∈ range (n+1), Polynomial.C (c i) * bernsteinPolynomial ℝ n i)
    (hB : ∀ i ∈ range (n+1), c i ≤ B) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    P.eval x ≤ B := by
  rw [hP, Polynomial.eval_finset_sum]
  simp only [Polynomial.eval_mul,Polynomial.eval_C]
  calc
    _ ≤ ∑ i ∈ range (n+1), B * (bernsteinPolynomial ℝ n i).eval x :=
      Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (hB i hi) (eval_nonnegative n i hx hx'))
    _ = B := by rw [←Finset.mul_sum,sum_eval,mul_one]

#print axioms upper_of_bernstein
end A344388.MomentBernstein
end

-- HighBern.lean
section
namespace A344388.HighMoment
open Finset

private theorem bern_monomial (n j : ℕ) (hj : j ≤ n) (x : ℝ) :
    x^j = ∑ i ∈ (range (n+1)).filter (j ≤ ·),
      ((n-j).choose (i-j) : ℝ) * (x^i * (1-x)^(n-i)) := by
  have hIco : (range (n+1)).filter (j ≤ ·) = Ico j (n+1) := by
    ext i
    simp [and_comm]
  rw [hIco, sum_Ico_eq_sum_range]
  have hrange : n + 1 - j = (n-j) + 1 := by omega
  rw [hrange]
  calc
    x^j = x^j * (x + (1-x))^(n-j) := by
      rw [show x+(1-x)=1 by ring, one_pow, mul_one]
    _ = _ := by
      rw [add_pow, mul_sum]
      apply sum_congr rfl
      intro k hk
      have hi : j + k - j = k := by omega
      have hd : n - (j + k) = n - j - k := by omega
      rw [hi, hd, pow_add]
      ring

theorem bern_upper_at (n : ℕ) (c : ℕ → ℝ) (B : ℝ)
    (hc : ∀ i ∈ range (n+1),
      (∑ j ∈ range (i+1), c j * ((n-j).choose (i-j) : ℝ)) ≤ B * (n.choose i : ℝ))
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (∑ j ∈ range (n+1), c j * x^j) ≤ B := by
  calc
    _ = ∑ j ∈ range (n+1), ∑ i ∈ (range (n+1)).filter (j ≤ ·),
        (c j * ((n-j).choose (i-j) : ℝ)) * (x^i * (1-x)^(n-i)) := by
      apply sum_congr rfl
      intro j hj
      rw [bern_monomial n j (Nat.le_of_lt_succ (mem_range.mp hj)), mul_sum]
      apply sum_congr rfl
      intro i hi
      ring
    _ = ∑ i ∈ range (n+1),
        (∑ j ∈ range (i+1), c j * ((n-j).choose (i-j) : ℝ)) * (x^i * (1-x)^(n-i)) := by
      simp_rw [sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      rw [sum_mul]
      have hfilter : (range (n+1)).filter (· ≤ i) = range (i+1) := by
        ext j
        simp only [mem_filter, mem_range]
        have hin := mem_range.mp hi
        omega
      rw [← sum_filter, hfilter]
    _ ≤ ∑ i ∈ range (n+1), (B * (n.choose i : ℝ)) * (x^i * (1-x)^(n-i)) := by
      exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (hc i hi) (by positivity))
    _ = B := by
      simp_rw [mul_assoc]
      rw [← mul_sum]
      have h1 : (∑ i ∈ range (n+1), (n.choose i : ℝ) * (x^i * (1-x)^(n-i))) = 1 := by
        have h := A344388.MomentBernstein.sum_eval n x
        simpa only [A344388.MomentBernstein.eval_basis, mul_assoc] using h
      rw [h1, mul_one]

theorem bern_upper (c : ℕ → ℝ) (B : ℝ)
    (hc : ∀ i ∈ range 49,
      (∑ j ∈ range (i+1), c j * ((48-j).choose (i-j) : ℝ)) ≤ B * ((48 : ℕ).choose i : ℝ))
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (∑ j ∈ range 49, c j * x^j) ≤ B :=
  bern_upper_at 48 c B hc hx hx'

#print axioms bern_upper

end A344388.HighMoment
end

-- HighNumeric.lean
section
namespace A344388.HighMoment.Finite
open Finset

/-- Match the order of the Gaussian and the baseline truncations. -/
noncomputable def km (j : ℕ) : ℝ := centerL j + sPoly centerV HrBound.coeffs j
noncomputable def bm (j : ℕ) : ℝ := baseL j + sPoly baseV HrBound.coeffs j
noncomputable def powerC (j : ℕ) : ℝ :=
  if j < 48 then (km j * GaussMoment.mom j - bm j) / 16^j else 0

def rawC (j : ℕ) : Box :=
  if j < 48 then
    let kc := plus (il j) (ipoly iv HrBound.coeffs j)
    let bc := plus (bl j) (ipoly bv HrBound.coeffs j)
    byNat (plus (times kc (gm j)) (opp bc)) (16^j)
  else pt 0

def bin (n j : ℕ) := n.descFactorial j / j.factorial
def bcCheck (i : ℕ) : Box := isum (fun j => times (rawC j) (bin (48-j) (i-j))) (i+1)
def good (i : ℕ) : Bool :=
  let b := bcCheck i
  decide ((b.c + b.e) * 1000000000 ≤ (55882640 : ℤ) * S * bin 48 i)

theorem enc_raw (j : ℕ) : Enc (rawC j) (powerC j) := by
  unfold rawC powerC
  split
  · rename_i hj
    have hk := (enc_il j).add (ipoly_sound (a := iv) (x := centerV)
      (fun n _ => enc_iv n) HrBound.coeffs j hj)
    have hb := (enc_bl j).add (ipoly_sound (a := bv) (x := baseV)
      (fun n _ => enc_bv n) HrBound.coeffs j hj)
    have h := ((hk.scale (gm j)).add hb.neg).div (d := 16^j) (by positivity)
    simpa only [km, bm, gm_eq, Nat.cast_pow, Nat.cast_ofNat, sub_eq_add_neg] using h
  · exact enc_zero

theorem bin_eq (n j : ℕ) : bin n j = n.choose j :=
  (Nat.choose_eq_descFactorial_div_factorial n j).symm

theorem enc_bc (i : ℕ) : Enc (bcCheck i)
    (∑ j ∈ range (i+1), powerC j * ((48-j).choose (i-j) : ℝ)) := by
  apply enc_sum
  intro j _
  simpa only [bin_eq] using (enc_raw j).scale (bin (48-j) (i-j))

private theorem enc_upper {a : Box} {x : ℝ} (ha : Enc a x) {m : ℕ}
    (hb : (a.c + a.e) * 1000000000 ≤ (55882640 : ℤ) * S * m) :
    x ≤ (55882640 / 1000000000 : ℝ) * m := by
  have hh : ((a.c:ℝ) + a.e) * 1000000000 ≤ (55882640:ℝ) * S * (m:ℝ) := by
    exact_mod_cast hb
  apply (mul_le_mul_iff_left₀ S_pos).mp
  have h := (abs_le.mp ha).2
  linarith only [h,hh]

theorem bound_of_check (cert : (List.range 49).all good = true)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/16) :
    (∑ j ∈ range 48, km j * GaussMoment.mom j * u^j) -
    (∑ j ∈ range 48, bm j * u^j) ≤ 55882640 / 1000000000 := by
  have hb (i : ℕ) (hi : i ∈ range 49) :
      (∑ j ∈ range (i+1), powerC j * ((48-j).choose (i-j) : ℝ)) ≤
        (55882640 / 1000000000 : ℝ) * ((48 : ℕ).choose i : ℝ) := by
    have hc := List.all_eq_true.mp cert i (List.mem_range.mpr (mem_range.mp hi))
    unfold good at hc
    have hd := of_decide_eq_true hc
    rw [bin_eq] at hd
    exact enc_upper (enc_bc i) hd
  have h := bern_upper powerC (55882640 / 1000000000) hb
    (x := 16*u) (by positivity) (by linarith)
  rw [show 49 = 48 + 1 by rfl, sum_range_succ,
    show powerC 48 = 0 by simp [powerC], zero_mul, add_zero] at h
  rw [← sum_sub_distrib]
  apply le_trans (le_of_eq ?_) h
  apply sum_congr rfl
  intro j hj
  rw [powerC, if_pos (mem_range.mp hj), mul_pow, ← mul_assoc,
    div_mul_cancel₀ _ (by positivity), sub_mul]

end A344388.HighMoment.Finite
end

-- HighDrive.lean
section
namespace A344388.HighMoment.Finite
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

/- Only literal integer tables cross chunk boundaries.  Each one is checked by reduction. -/
deriving instance DecidableEq for Box

abbrev RowPair := List Box × List Box

def readRow (l : List Box) : ℕ → Box := fun n => l[n]?.getD (pt 0)
def saveRow (f : ℕ → Box) : List Box := (List.range 48).map f

def drive (a : ℕ → Box) : List ℤ → RowPair → RowPair
  | [], z => z
  | k :: ks, z =>
    let t := drive a ks z
    (saveRow (step a (readRow t.1) (readRow t.2) k), t.1)

theorem drive_append (a : ℕ → Box) (p q : List ℤ) (z : RowPair) :
    drive a (p ++ q) z = drive a p (drive a q z) := by
  induction p with
  | nil => rfl
  | cons k p ih => simp only [List.cons_append, drive, ih]

theorem drive_eq (a : ℕ → Box) (ks : List ℤ) :
    icl a ks =
    (readRow (drive a ks ([],[])).1,readRow (drive a ks ([],[])).2) := by
  induction ks with
  | nil =>
    have he : readRow [] = fun _ => pt 0 := by funext n; simp [readRow]
    simp only [icl, drive, he]
  | cons k ks ih =>
    simp only [icl, drive, ih]
    rfl

def finishRow (a : ℕ → Box) (t : RowPair) :=
  saveRow (fun n => plus (conv a (readRow t.1) n) (opp (readRow t.2 n)))

theorem ipoly_as_drive (a : ℕ → Box) (ks : List ℤ) :
    ipoly a ks = readRow (finishRow (row a) (drive (row a) ks ([],[]))) := by
  unfold ipoly
  rw [drive_eq]
  rfl

end A344388.HighMoment.Finite
end

-- HighTablesV.lean
section
namespace A344388.HighMoment.Finite
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
private def v0Ks : List ℤ := [-35072912, 43794435, 108080656, 48897420]
private def v0T : RowPair := ([
  ⟨-14315356800000000000000000000000000000000000000000000,12⟩,
  ⟨-6875545107771440279028787050000000000000000000000000,540004050000000000000000000000036⟩,
  ⟨20959148545502257276080911149092195470857618576000000,3022253329802354587716282288000070⟩,
  ⟨-8574392497367559372427827097046698290423714735925504,3844211673700306794142766760641056⟩,
  ⟨-4918558856540013386301430605681131745983911590778412,4025836570249086681676958587628254⟩,
  ⟨10039682522049421421161380209374838897066110037426442,2999606885373911875306245053468094⟩,
  ⟨-7859981055961251603141517074823983188444240130535444,1784028640667191396418746274645370⟩,
  ⟨3047714004693599725637792908391137207830136391280526,1001411713488453565537385884924222⟩,
  ⟨707168097288444750512740668211469053770587244226894,803212189236768841999013473574356⟩,
  ⟨-2130220622681416870098311532332777548164256942019484,640189933629519214298092939224192⟩,
  ⟨1754789496205722325515696227899600511711983396625876,408732985565686480629892699315424⟩,
  ⟨-714992293327901061710778002860164138843978637973808,224198035684096891928860347215012⟩,
  ⟨-127032772971879478270245104139415568284321872732222,169510131134540423328082638578662⟩,
  ⟨461142855342266697273166547131981343693774164870718,138659537275113897403170855187604⟩,
  ⟨-390638326428644321523169047973464305180814010657364,91798878494918100060524481235870⟩,
  ⟨163675611990614687116378308757502410192639258960332,50307262266705420044932582084490⟩,
  ⟨25094275886651274504624786469223789567689434919144,37025331085763604267051840152392⟩,
  ⟨-102260096415847320443804491740153946975411626984360,30727404780415188358075106581044⟩,
  ⟨88148945049054922705930873942716828910957646767406,20806656144198899675773182824532⟩,
  ⟨-37599445472868362526697916053600221756463288367158,11424799629539380474830895665062⟩,
  ⟨-5224421336348364130287562288602209068539848882878,8274091196258642389627900460208⟩,
  ⟨23088980987270223578849292384516016482473549974788,6931109750323579928063258728402⟩,
  ⟨-20143324274799651022456066529069111791547787620426,4767209841525445150901049417568⟩,
  ⟨8700093872609793086389011741259021006187089262338,2623568678300652841684549735528⟩,
  ⟨1124489422607781050776933652463918845922311148274,1879131488325573992978002551512⟩,
  ⟨-5283734642447663780269197519722181098522122930780,1584529539736030922253118115828⟩,
  ⟨4650604468878133925357186098150737112267340823042,1102563102091239087996126727106⟩,
  ⟨-2027428171334819561187051399631162378375443721274,608040488587577729203135334952⟩,
  ⟨-247657068053211074405119225689200296115081026058,431927697730136755512863038858⟩,
  ⟨1221670377576381505923644126739087138488846024078,366009049340896109543321297686⟩,
  ⟨-1082655768388888096946387691515357784911226184504,256995052320999977719677773744⟩,
  ⟨475417147080877379388651274910204689642759381430,141984720158646589595925329650⟩,
  ⟨55468890330349136187356788884937606283171532120,100206642984561487004480642866⟩,
  ⟨-284772664482767241452273453361282262231706417684,85239648874294586592009275298⟩,
  ⟨253751960735223193913045474287971515485544135346,60290183930659730986276409512⟩,
  ⟨-112080000606746697726186665095311920304198942144,33361538163702166833992725798⟩,
  ⟨-12584218782485777147727329708961969733940286876,23420287476396463295484748594⟩,
  ⟨66818429140553066444290511000379130696758540494,19983610314046138149078154608⟩,
  ⟨-59808029579855495279846037571935328122726734936,14220279588848815471126254604⟩,
  ⟨26544295221896458125649675478676269926441254510,7879534728331566096442866204⟩,
  ⟨2884054143421601986381067209811621269242123442,5506883864164529548626388528⟩,
  ⟨-15763322787180447222663608506886621741124493978,4710718971108774043892881392⟩,
  ⟨14162839655796809598528490490984046450921690894,3369353796319657448251338582⟩,
  ⟨-6311407580923851961450686281219630947740098004,1869207419633029385233673594⟩,
  ⟨-666409684639062474094086193697734138344470694,1301356947427019337020595992⟩,
  ⟨3735714503618205052045150184911414340964899160,1115577919430274779163239750⟩,
  ⟨-3367262083353939987241850007840852723061797794,801446533652813137769650832⟩,
  ⟨1505791139996186461542369823436942895320854300,445084141735836291953280520⟩], [
  ⟨-510298500000000000000000000000000000000000000000000,12⟩,
  ⟨13761256524011772938041008160000000000000000000000000,1080806560000000000000000000000022⟩,
  ⟨1046322892324545197792198927674548169476531820000000,1785565855590480772660094660000042⟩,
  ⟨-5633408400328469510472534981007881502809865153333334,1425297002257147439326761326666736⟩,
  ⟨4624054840026085138974076754476819765527976894999994,726344835761113784051721885000098⟩,
  ⟨-2009221351922327258037500909279091361579421970000000,261567423931746795443349110000130⟩,
  ⟨883660687737140926346789445727076648917146333332,204137713547672543173234317666832⟩,
  ⟨811190096934323515014770969594701660692109004571422,185321793888254579211822145143056⟩,
  ⟨-745510882371552501997861354293201554034102397357146,117104575561485691714461283500234⟩,
  ⟨347213524411365301492354715640461846650048629206346,47034571764777167386034751111380⟩,
  ⟨-3278164640593282117845948181809279024907624259530,34573554097517487103477511650304⟩,
  ⟨-148069645715849221033845047832719761072236294234850,32470145105482311172656275432162⟩,
  ⟨140849701772697259399640696028320156793202986177568,22124619417470949395164410437878⟩,
  ⟨-67370259218092030546887737635375630432395093526102,9283449225346052407104877721572⟩,
  ⟨832856296782093075077782424064174081916462992758,6640318442335345763730410295102⟩,
  ⟨29596052277380526317330646374725875617087944684120,6337697270493906554522498433824⟩,
  ⟨-28626751188996463287818796138895729614975362407752,4496679561574708390277862938030⟩,
  ⟨13885742761387615601477699435993388630085071376042,1932820276852413828560415809386⟩,
  ⟨-188928726942141844074263463610498950600983448974,1358992342850090694399654652664⟩,
  ⟨-6214137546363326686967838870598374877141323648890,1309422387281523883314209079728⟩,
  ⟨6069934524975974836922568436018782513125799235350,953463085571778694572216226170⟩,
  ⟨-2969732562336566343440804735699575663317781430624,416223778321956999998063727314⟩,
  ⟨42172041714652418516043195492866207517781212678,289057766895117811820306428534⟩,
  ⟨1346006482575408456763447723102606888698241610146,280265540144330975491662617154⟩,
  ⟨-1323275578030523455954790859170120236540077688766,207859641730773984392344398914⟩,
  ⟨651181572924614627605413272176116258277283440514,91732610720150776290485819510⟩,
  ⟨-9438812385233383660977149567031542289079432170,63098908740549295852236793304⟩,
  ⟨-297897372715680046587250214373775711290707457048,61452987052502936315022012780⟩,
  ⟨294200395060992559088311945564475673096668284716,46212889990341455717644446014⟩,
  ⟨-145379190691245207777408847646874025664902113910,20561378932828314477284390722⟩,
  ⟨2127463875853895665653411996238402659300058576,14033790956964716619702651996⟩,
  ⟨66981586953768291189153226306335656735706096766,13713404233001332971696495634⟩,
  ⟨-66373385551546436570785230167537988262359110756,10425907022131060597391891998⟩,
  ⟨32901022420184165358583404776151907424001425540,4668329022105629638037723656⟩,
  ⟨-483203648145008632500709125659749450869755968,3165609202252945374727456110⟩,
  ⟨-15244371018162205602900336944485445544533981254,3101371599237330653410913128⟩,
  ⟨15145092336085437254062936510834751559118785448,2378985541049254475857456142⟩,
  ⟨-7525590034628030894473238320582588083754908278,1070685841873594586383174744⟩,
  ⟨110542975666101431873196931875416730941208604,721996169986174620647427202⟩,
  ⟨3502930887495269717479097724822024485819577716,708814090536378866571372866⟩,
  ⟨-3487249451116701048949271086664342533878860798,547775862843163340447364924⟩,
  ⟨1736166481427080060173864337379127411748113758,247576455190681145603728194⟩,
  ⟨-25454033633358364393324910254562511743268722,166137757989659149317648632⟩,
  ⟨-811216990379875633747746521265546006060910722,163381624684164194410094356⟩,
  ⟨808924385468607007722534246345381787200738804,127065545334890693539206122⟩,
  ⟨-403366837054475160315887925155279100144953996,57634395392519014409068386⟩,
  ⟨5895091091664423967258262514354248516086526,38509751701504316923571996⟩,
  ⟨189079800399197860404424172159176314905869258,37924554667822998923131080⟩])
private theorem v0OK : drive (row iv) v0Ks ([],[]) = v0T := by decide +kernel
private def v1Ks : List ℤ := [187749583, -185653370, -284908167, -187739416]
private def v1T : RowPair := ([
  ⟨32950418200000000000000000000000000000000000000000000,24⟩,
  ⟨15994318914192679342434959070000000000000000000000000,2396537750000000000000000000000104⟩,
  ⟨68000943153501792493624469880629720549845101105000000,16745774139308429906604068791000268⟩,
  ⟨-47312970982840623303285159350570990905707791703807878,28429490560506296905487280530728500⟩,
  ⟨-145937297591911256646624306176394725739062564870345512,74972237310943845492894596710925140⟩,
  ⟨238021427267450105241270046487155815675715345900180806,108299326211831460548793790021239330⟩,
  ⟨-93930263132606971146818257630810020157462842727031246,132048551428575486102986825940842626⟩,
  ⟨-151784321488297161495712090032898443804244346054141490,168241318955412669003088124611620564⟩,
  ⟨288374479450635562613228714816099650596998719194981488,187919418884968132661036112277971528⟩,
  ⟨-229900032063374618155116276111876376995952144800602568,173488094770761277425037153451805710⟩,
  ⟨49781541036234004460018903700683021081219643977585430,153825353769239687782794055376429370⟩,
  ⟨115926926835911965291917917967092465143461905082351416,143639970621624831288886462558992590⟩,
  ⟨-177446900844339406122586037822840053890456189658970598,127204047656165846616966638349475334⟩,
  ⟨132864944005706923951408137487335986398888033426234388,99021627036781813422200323959548104⟩,
  ⟨-40138286592561118494923170172650337652606728900506562,73973717742885187722746866065166214⟩,
  ⟨-36837832686163548487857377312173307321863799567272964,61095342613609134547811345140373258⟩,
  ⟨65701082754227254522873581807246238945146034328621130,50827176925358291752430434483065704⟩,
  ⟨-51155947660566565457605402044614178475470703141729910,38120199286304685433879043613671792⟩,
  ⟨18048892768236291509619779518005497190569583513494978,26821523765910818274374803054200642⟩,
  ⟨9599909541367637073723883477244293812017122269967720,20887968991064061624466122714798278⟩,
  ⟨-20560913308032088514562803606823461648236341919355472,16868727273035042607378034317032992⟩,
  ⟨16711910639649511069878080214729593124902246538565736,12499130592327064607949342496545536⟩,
  ⟨-6467707767819269043476920062723404746445938276720084,8556656835246422654671851120922518⟩,
  ⟨-2295914099944480691004202421765616587398412193110044,6443356613203999208560202784186090⟩,
  ⟨5948183721428802780978070561254394227940230233068216,5113862733190020183006424788124362⟩,
  ⟨-5021738260602682282013961024850087161420521199220656,3772928031089739670237938744929422⟩,
  ⟨2070165861705470869090815821686358288999597215176770,2555116365577657475461080553978046⟩,
  ⟨521975151447122208658552760096794034864010241178604,1880668939084754526317260501803752⟩,
  ⟨-1647349062246025950378769770177414221508791394863202,1473447363015519170090809590873590⟩,
  ⟨1436966508403708953916411012573854134564136783477434,1084523491577041622425745346654794⟩,
  ⟨-620697488502372998112649940399317017850274292627402,730615216738206437746668883086330⟩,
  ⟨-114208767157640651161411480431260290257200869612322,529407666778737292780130915390714⟩,
  ⟨444125431952289088909452855696114964903274293522066,410841392362070134138337353425918⟩,
  ⟨-398502165358466629530843415068337525429498285713358,302046918918751418829944229442990⟩,
  ⟨178511688161914173809457442286875515111250619257350,202945771943266083288155394837474⟩,
  ⟨24099035362346235258600710501817588855897706114818,145398789723962953171817883705030⟩,
  ⟨-117620953200554907537088820442871791412586699748286,112015625406025122203307841692564⟩,
  ⟨108172248866944645382002241130816901687835573647302,82312730408256012334205015870954⟩,
  ⟨-49902913266498673858316103123373691519339390623890,55237579005483731128422930828294⟩,
  ⟨-4877798762872303290166467595200133369176945037650,39237435239020797700139067091650⟩,
  ⟨30765112989852470376072308039748007737750947390150,30054664795196108074898935575980⟩,
  ⟨-28915931237621827972572903709507970571613529899710,22082772258469934655269237974810⟩,
  ⟨13669723748601951983487739932915086856552928022850,14812454985359626729727973608788⟩,
  ⟨933133449107310709973568255583967668461635162772,10451875634386886676717838266230⟩,
  ⟨-7974522500884086996920815679185470656153491611812,7968292467779468326024887043178⟩,
  ⟨7641950964452379822022410091394102465624761339462,5855381004215074002606164184972⟩,
  ⟨-3688350247347137816855972062501261459213021753602,3927690585953540813446521661342⟩,
  ⟨-163076293702165508849127211154739610146306941152,2756651184053763866528892293510⟩], [
  ⟨-301693900000000000000000000000000000000000000000000,24⟩,
  ⟨13939378789277633518822071250000000000000000000000000,3929888230000000000000000000000074⟩,
  ⟨-11142209378869859433179720749181031706175275521000000,9236014237314667892630035493000210⟩,
  ⟨-89979278846213499625405237831408955475876317342265118,29019599831772678644212215218437106⟩,
  ⟨89534705111280896427902916582543835049559484507806814,37681532935920789088892646159194310⟩,
  ⟨21058241664975832798461256194522107148934670703813986,53533553257626926427578616667392282⟩,
  ⟨-122681180481340287750064691213439853186843892294040768,68339817848151722430775615765577434⟩,
  ⟨130737382821020043803411917727100768033780122750157804,70154406709754267430338871917758816⟩,
  ⟨-56556848350802669224692522420138622995776406085526540,61467160851236591231188001739273382⟩,
  ⟨-32890922959017037221511799118668743364211415183569284,57369771076598506149843368677344054⟩,
  ⟨80611629909642763475868471115060799255774978910016112,51690778969209502369533751976665046⟩,
  ⟨-73183117155936599902239397290280750186343797836400844,41032059780599621735683167482051272⟩,
  ⟨33335145554505515434062948054704748520981710823817238,29210344318089393662043729541996364⟩,
  ⟨6719544327034336294274588006349508049622752690761040,23030422333358052132636090573406006⟩,
  ⟨-26955596946492378637437222930715964250515795992435798,19201170859536963022941625152691722⟩,
  ⟨25553276039468565493706298721228650737956758776509738,14677913641604036953115063101871124⟩,
  ⟨-12419759895328397872696787679537320225369983779479234,10009520731972627480179316456437614⟩,
  ⟨-873771709888935150827451523597114528834365661814276,7387386592868414148582228685984074⟩,
  ⟨7729509594919863924112990529160350440785041903227002,5940456165623285212317511360766154⟩,
  ⟨-7687090509714291718213808552114123743466574782114142,4488869618914377623612089954673880⟩,
  ⟨3918460940595555723405360545774957823825083368732780,3020201361508386818753095600362246⟩,
  ⟨5735940619977909519300246593798948047928365857868,2155654439659430870075325194205608⟩,
  ⟨-2084511121832438025901012811600316477797124153831890,1697605009991290162874527296261788⟩,
  ⟨2160727835508895830337795430011551011652854611621440,1277270444822875407514483137222928⟩,
  ⟨-1141505324553044516202113304323521573134070489004664,855504982821754987633090414395934⟩,
  ⟨48206306225844298697788175655329878499412066872106,598640072411436167984761575489696⟩,
  ⟨545193672781531380098302119478883436510794619649276,465018836383939316440543524671208⟩,
  ⟨-585289102007466324494953794589330774165292449927176,349303608488824297066511362296318⟩,
  ⟨317952823659499109826418108326537410419559316369980,233703537400741274353531658206878⟩,
  ⟨-23212686951959769190401978391634020563126890806210,161432911392365179960113130413650⟩,
  ⟨-140138298778482079899960090957749767907778396709124,124181869145320855765171889509616⟩,
  ⟨155014676043428440616591568972125839321852207162834,93233519724981172737657191939610⟩,
  ⟨-86126400875347363795634924036137268503339706248338,62400868392667168825530421043282⟩,
  ⟨8282529809258857718137486369507804712933750922714,42716014822749083006832431574862⟩,
  ⟨35638794706628058213968765511115677518404984586728,32618396516716985535753029704772⟩,
  ⟨-40455897495887258243891050638032606865318194499608,24489970776362845580864090407122⟩,
  ⟨22900085702255657943411577731841998430076781938036,16407705242663567925494198119290⟩,
  ⟨-2619929353837701650341346844004793468700188364972,11157379922310968255771429016776⟩,
  ⟨-9000466370664993327387596807758679708229022101780,8470808433152877250152778302720⟩,
  ⟨10451449085322778841793929396382783530030002867822,6361707492750198226891400311438⟩,
  ⟨-6010013138975664534650856094020552302798740216086,4267760647254923284190173800590⟩,
  ⟨776825085924422856848821150343919488276261124340,2887429975484571071683401606912⟩,
  ⟨2262304632459030541774623170520649727539786412962,2181924102798766238038683917024⟩,
  ⟨-2680385174475440525343518312018707038130639279798,1639325151017523306527264351758⟩,
  ⟨1562369800415645020705412081746185562713134334968,1101302930741172479105426763548⟩,
  ⟨-221310298965504612182941279155545025997984763718,742139021513535485477883856348⟩,
  ⟨-566753702628275472713168358526573748610745034528,558627762071294648821965428210⟩,
  ⟨683694541009191907201949385621849118144298043334,419902311782782618754697262644⟩])
private theorem v1OK : drive (row iv) v1Ks v0T = v1T := by decide +kernel
private def v2Ks : List ℤ := [-1096151716, 527498999, 1036718266, 738247222]
private def v2T : RowPair := ([
  ⟨-180336580000000000000000000000000000000000000000000000,36⟩,
  ⟨-105603791128332384097659491960000000000000000000000000,11946830980000000000000000000000202⟩,
  ⟨172111151755835782510470704313979204662948666475000000,57928112816368324306465304143000674⟩,
  ⟨-46298548356416569991380764686528030768567123640661012,123645624641150802363044935988884962⟩,
  ⟨-775017977152907956968368882975267527100529277172463442,397045094788270568531861297142875256⟩,
  ⟨1222330594129773420509254503001657198212866002373396734,685310967322527993591386635011416784⟩,
  ⟨401703341161203522364390373458116065357824454602258856,1348370509717699612542573595688331730⟩,
  ⟨-3047607924318173478233556580065148956975478848274485720,2410976971429256918722194133466281906⟩,
  ⟨3519630094655983313393922650310033054389268809797309304,3350446867556759308217364990437173690⟩,
  ⟨-356967478440727357168682201644391212063608270591419712,4506260512564591430832629589899851366⟩,
  ⟨-4192327585820203292315593259613736814378568772336552376,6058734731992463447221829554782630252⟩,
  ⟨6269622908125526931125248889207349426722307945637245784,7131688301392828428655889513502941560⟩,
  ⟨-3998543840847879071437967210455443180676482912307661636,7518532898797848207831738561871883772⟩,
  ⟨-1011550308945280774495330056914691693040837509500159906,8035400205190426223985909678169661802⟩,
  ⟨5237774510794361782427371829058949135130829888461241146,8476105728778492456531429773838829248⟩,
  ⟨-6066617134648651396186149732675141781761725121144182176,8189447384809802270541816620175169612⟩,
  ⟨3459512102394316647308880390738226223381741757855572208,7321961432712017815063199369337095186⟩,
  ⟨495446775645846285293869665905775875593017249112063976,6686671681170742274799390002270310588⟩,
  ⟨-3339317987897855575650535651713058548103226990786828520,6194712314682130648856984273215478324⟩,
  ⟨3812854762692629417601717946435905560399797526340916522,5426376997282391562169599543761763508⟩,
  ⟨-2287629052993826858753074426327194194688324914430833054,4435531131634945750205657028938027108⟩,
  ⟨111071938045468135787289959060145602914169150529910548,3675112164903906875588953494930848494⟩,
  ⟨1421851825438310539589857292845869145215222483714154784,3158051214192307389606734365358034494⟩,
  ⟨-1754145980260531150747252007709058683689456801563801412,2634744578374441557813137681534293954⟩,
  ⟨1126693022825390940936221362789711047976285091377726382,2061726852541369872847756217081042882⟩,
  ⟨-185374982263389200056361047970497793387152535052815274,1614402238309979344471469489784588666⟩,
  ⟨-494015763111945681624461489173224918160389706623238068,1322836717810562634651110017446049838⟩,
  ⟨676452691323983038625811549020907350228775372296926268,1072220023751977769067235058101760604⟩,
  ⟨-462379855330355031769942323024907005189797226392847798,819738591719827993862316040447818792⟩,
  ⟨110734795976877123469944266837290942925873834545032376,619930306464194469598257450006935562⟩,
  ⟨152378110475327732541757031129163866054638679452749200,491829539370875089662820816817126430⟩,
  ⟨-234312145791168081064077743771084562421646644639382194,391069150087483542894286571456429954⟩,
  ⟨169140220963311749307831506231865427994534363874988966,295179479378657437323275350848146012⟩,
  ⟨-49506143033485690818079696408449033123496419397355270,218261172249205167556170636330250284⟩,
  ⟨-43450377187636508424947696992927316193235540273002272,169148578496381531475035819573570064⟩,
  ⟨75650609022514377331269630336204726362147894104382180,132582787038118535450438764998193718⟩,
  ⟨-57293118790995882537935521076503263612121385317083986,99264818146762662593059831642175588⟩,
  ⟨19086997717063603745899383811681096388762375118533650,72275978731387551390227453369690434⟩,
  ⟨11701204835135290393502341623943943105222562968525410,55041493979494613981415513401584536⟩,
  ⟨-23260724353563560615895644912472231256518741727114580,42672165134537001998420944972934414⟩,
  ⟨18384070541598179522021361952770368881227942983120258,31775794445703670745503200307223800⟩,
  ⟨-6718297463875357005115081999384021327301623662428962,22883149899805293951258410106151828⟩,
  ⟨-3010695599406061411447511912917054493263652618113968,17193588228779331976910312437803932⟩,
  ⟨6902899327677130753139957754515938136713375621348372,13214936616177003197308530739231914⟩,
  ⟨-5669071154806422870258335529765623076132782137088504,9803486985428692746376088126527210⟩,
  ⟨2223118363695045339201093830761356628323815652498420,7003890416433511031519667162610562⟩,
  ⟨744386922569128152180670352660669427208219293160816,5206535857139067655124159198286816⟩,
  ⟨-1994577938157171002817847068533367719369075142001548,3973620735287480940450925948080184⟩], [
  ⟨-21376516200000000000000000000000000000000000000000000,36⟩,
  ⟨62030897155721924930910847470000000000000000000000000,14297070890000000000000000000000158⟩,
  ⟨44252052267259709157071072675419138231763797306000000,39398475692418576867319164996000588⟩,
  ⟨-309516396463895686912791482683615264252860405461639536,120630534843620347666868240884947462⟩,
  ⟨331563433502370112675716434673472522387722949575358958,199266259556058817847259707128007986⟩,
  ⟨571630346981506814261694212402978890333045887323833374,503590862819273526631207610961204908⟩,
  ⟨-1485323624131348100636445871667998906552837998563191066,877484349014879789276053733247825996⟩,
  ⟨955814887958564895529427972473236061954391258535982190,1223768276940833336471528650500455952⟩,
  ⟨956392596669422953004980949266633728193645395216685950,1827577070681031246921692857907975634⟩,
  ⟨-2587714603537820529656291150614686431689560683236953856,2426181194544482927455485239203447412⟩,
  ⟨2403439465224639061077996235732516074028259407470618692,2708096119752098781169996978890944246⟩,
  ⟨-446159338521200163722788221111351335401920155070305826,2923063133406900002870003279993152670⟩,
  ⟨-1827159705738412859984515029934988812953928473126537552,3209251581320865545413260865641568386⟩,
  ⟨2860538531831300466428634091592443084609115202166540524,3256813627338827946981063799729378728⟩,
  ⟨-2151983080929096676957537617932201704633914736792494410,2959656450533673637366498858173402058⟩,
  ⟨404094301251834177704126406594889834336044005687498766,2650724265642096853911963007960892666⟩,
  ⟨1187502813179074182921335540979451567191445270293693856,2467788949039020040521312981616695890⟩,
  ⟨-1793087243828725310546320409121426487442102073228473932,2214785576547746910627040394449927092⟩,
  ⟨1350173808446441060306502021049727283938522609647299210,1821238641824719748133344700132555314⟩,
  ⟨-386865379902405910463030621083078612821708275014139522,1460866266450671155976587804480581452⟩,
  ⟨-448827666646979459169542203342000034608555762006546234,1240454636897447616577852162203562600⟩,
  ⟨781101880075554502585555110131673283832593383415252002,1050051267166559005068950358145369918⟩,
  ⟨-618787898763066106005313784622585461628634099156858614,828523034371652281778143586148564276⟩,
  ⟨219381162024658530427041264613859884484867162915214826,628222249018467787860325574746399806⟩,
  ⟨133004392514394437249118088171178752600165584273050280,505011014190231649870375796038847480⟩,
  ⟨-283651033513569438402274139432711056345256041622221230,412916728103298205224010800527454294⟩,
  ⟨237630765942691783998491017391772576101373560437895816,319086731166186042500365517640758158⟩,
  ⟨-95774188511086367974166040755738815608191289773449200,234695700153312868892661711853128888⟩,
  ⟨-33794735084461104128531159184000944291232988481182850,182075849955779037959367109630047660⟩,
  ⟨92880264425867277757489310484680818162588339258680530,145454545639397407798028343252853970⟩,
  ⟨-82048152111789373069635806698901967452577138599706452,111062842655006412661168157513267340⟩,
  ⟨36112341483813674841932110505837675616372630852459090,80427842008153144692514267564109014⟩,
  ⟨7509530198966454227870107026090086955204359811056208,60836755981457429594537170503690844⟩,
  ⟨-28501330779654357090797814561318721702677317499778480,47747531186001728582553616327175456⟩,
  ⟨26437372449995618301317182857841237918705077053115494,36156240494710372628032763682123812⟩,
  ⟨-12425257683925358250291462119815978609941350292389594,25936874512052583264904842581846756⟩,
  ⟨-1408930701172982401705056072219500498870093129238122,19267092771495085478674228083892532⟩,
  ⟨8371891781558003791476503752863415948134576116687168,14918925818474266664946438707857096⟩,
  ⟨-8121614691852610695710704570686633953353523393479104,11230870219899165092743123458527462⟩,
  ⟨4019263277168176760880649733400808807838819340493208,8007864157048716081227782785242602⟩,
  ⟨185720872856962457660105072808767152188471265706262,5869074974366472330671211879721104⟩,
  ⟨-2384077130880127614933146091182666716293129608740166,4496653592071810725651093678285132⟩,
  ⟨2410300474636423213178239572104600643912496348839538,3370442827922380223040693730576154⟩,
  ⟨-1244182734571999298000667453697089062484051575413634,2393574419829871538798359924753120⟩,
  ⟨5494258924078887195598721996047627221689559061760,1736253675734667258999771540257988⟩,
  ⟨663564557597829515143032866083351293601895196597400,1318948130485997857241355259801296⟩,
  ⟨-697020782132474939937038090433603978517820510525176,985372840168280464366880685975074⟩,
  ⟨372761870878582937012252641421321036451631675037134,697883083249652731870623087531502⟩])
private theorem v2OK : drive (row iv) v2Ks v1T = v2T := by decide +kernel
private def v3Ks : List ℤ := [6890859521, -622203938, -3805983158, -3168404415]
private def v3T : RowPair := ([
  ⟨889347687900000000000000000000000000000000000000000000,48⟩,
  ⟨567567450465785309204528218520000000000000000000000000,64817576660000000000000000000000330⟩,
  ⟨253535119382061424522841309835464350603661062491000000,225021523156891101520780287231001362⟩,
  ⟨-256717116822196506491215190516928042757058320506049122,527873836267782585053176129569763782⟩,
  ⟨-2479338946393905143911058956634367419457059659165168942,1638344107927210870638942237402994658⟩,
  ⟨3773062803214834575657571396318854671144257722737593792,3044861285193132359235980406223215598⟩,
  ⟨5252910809485388492199247384204775661248164815308708228,7664308858117949629856403143897642254⟩,
  ⟨-19502788550202939566495460202252166128350025191428596104,15479181556786873032557626460323796736⟩,
  ⟨14290033594430976707134108043163763725618829700943544472,25954549767159792476924433532490065962⟩,
  ⟨22469814042007274370296839343482587367587105598845560472,47556686524724494831416919473845338168⟩,
  ⟨-60693027656484316954925367713754283636198093304742206334,76051980768380152154927264767658760106⟩,
  ⟨50586956290184359240779443768917062611831322346727154838,105977394828490977915095825860986497454⟩,
  ⟨20492264749986727528911543762679063549011050831441849102,149115539071882999951794879705212332206⟩,
  ⟨-102508066257830725542323102923552418998755589680090006216,200855660956522974275125378636100079652⟩,
  ⟨121914593054456997631813632158435127414812220230649822836,244112352218158894865178957613874490844⟩,
  ⟨-48948582734673130668712852135699571421733765063728098888,281529888507159922446713407028071145732⟩,
  ⟨-71878065926301543154606877814817366930017573306599494300,326850378819275362812353831844059432604⟩,
  ⟨155553469528777056203195142900672231202087670705675367102,362821150517344485688595466556106825546⟩,
  ⟨-142927432977246218369606125773940325030692520349777565260,374561718532207061025963482791490816962⟩,
  ⟨43507889030738699055660907636477323926027695283571097356,375560215781924839078068160880667645402⟩,
  ⟨75974533217873253575340588774968012394373985737397908720,380017868726002253687983179797766427592⟩,
  ⟨-142142979787572618700106214259266852223721212393355244474,373675130046011523915193726327048734900⟩,
  ⟨123265748669819336152226437216803611177004732932714622600,347632781459121029429799741979273295592⟩,
  ⟨-42762508594628156265289337466004667691064277169697314338,315148555725284795527378783848612500684⟩,
  ⟨-44552994401601664100575119456217630934694473516724187066,290513481439772424470397092085585233370⟩,
  ⟨90815176817045551800512848944310078392325899961513299126,264629017596894980328372593603794129482⟩,
  ⟨-81059889965222055795857767909122685587212443212064662282,230802462415239080913695860826079443882⟩,
  ⟨33976021948571312441084019052018542340249834849105161612,195434423545421176207006590021995685544⟩,
  ⟨16748425487591246661898514625217032619716226414709326676,168962512933301956464304665538516364786⟩,
  ⟨-44611871367413363282555628024101014279834514111297998850,146359128346571786573416870897263920088⟩,
  ⟨42429596302733141566463578206111740551869876937396911448,122652800345454678405631265161888241288⟩,
  ⟨-20490480745345857195742397261490315024604182617897727440,99658232664518193447731621227837354202⟩,
  ⟨-4102052406136318388603506051759276948765204022050209196,82277641003171826448785942453212300708⟩,
  ⟨18400066389399956976382963148408779354273244247574172272,68711338955034447228953388570749278088⟩,
  ⟨-18892854414935785747468375501429097598216257772006811984,56035878727139051150199766088005000170⟩,
  ⟨10140188162166107308872294783468853509103468529337181548,44313553945371446196520758628995514578⟩,
  ⟨300884352927002623614070412475842060358214854840888912,35406760554881416093651821346369305472⟩,
  ⟨-6732780825469302386192011521440618734016963654849739562,28776496745831398461690529200411401130⟩,
  ⟨7509147770717935275520853551136288992657132962778488468,23024080211180614997245858571866934996⟩,
  ⟨-4379360154245052631462305550961755002534248680114659324,17876313125754724045755508317173822442⟩,
  ⟨355812532595170380363135579074909261545304264320621208,13944670645186633334889196292134952124⟩,
  ⟨2260441160008773747948136662799667647949796329753586750,11097246004064078078452714124424204818⟩,
  ⟨-2749668391349782581179355854791990189646558079103366054,8751593379336351574930709557515458242⟩,
  ⟨1717282065479049751368764098749231885441704479163323660,6706056950072054414402836056709924278⟩,
  ⟨-274550058782317753527232915104649617570077887107642166,5137516811383780980795201795593176020⟩,
  ⟨-711235752444480175608347817909852759471512176617508976,4021048012733761806889551449626866136⟩,
  ⟨947246272775171683992600493848367151483988075903554668,3135531707965996386593118600066507810⟩,
  ⟨-627249077191798381034877249744254747103639595824100418,2379295258095266120716844207609106792⟩], [
  ⟨233243531500000000000000000000000000000000000000000000,48⟩,
  ⟨36661400856152738672021853090000000000000000000000000,52356902470000000000000000000000270⟩,
  ⟨-153133427865981731268895635198567195887640884395000000,164090017505352075053781710867001248⟩,
  ⟨-880286057235765442649015073894993929453636438754841892,488418383572985340465412710746027340⟩,
  ⟨803204372740606588038516258360814468901956692834173116,878910698967904326174265595160647112⟩,
  ⟨3226077952558838924840584092821810213091547642746753980,2564657117785195301578734468114013392⟩,
  ⟨-7277644780525470777304098672269181797845304900058611746,4913163973267040236715971000351279780⟩,
  ⟨812799563918212320488026479018440452553513827772597912,9280699720090347821930070783413295270⟩,
  ⟨16136569011672636040018712428725471836628061819659853052,17954536477469210012093764819618101552⟩,
  ⟨-24975375391875400820011995760673565467401094501302388884,27849699574218484510515249329490317258⟩,
  ⟨7684626011853003820161102525808064153225662026966000474,40437392409157764375060618356203407038⟩,
  ⟨28488134888406549938636653684451687790090987762294202372,59687649484772405745544140386161167784⟩,
  ⟨-52465678202166900928339800881398128427815656994738838338,78767947564975807959795982062587375680⟩,
  ⟨37926709734725903748884051836072147531978221287833243448,93984525395947920254272172379706849614⟩,
  ⟨10351664953102075075156019537365834583579871339950092122,112241938782189823528197803940265491072⟩,
  ⟨-58473528221171252326429199258311714128680884400916614152,130820522239308171112575712905857598800⟩,
  ⟨70993791874899159603438812500087867097778026575871398004,140669121318653533404389126574321455780⟩,
  ⟨-38680442098472104763970437904094045480288031356991768358,142143446588922562063935648777419539090⟩,
  ⟨-16091624494373042185023159464822361847243278254696023432,145264206610104507274712058478047254896⟩,
  ⟨57795090086121967381793972618581447550617855944668780238,146410609897168529018543418301910803300⟩,
  ⟨-63082383874810929806780610603432671676935916603026269740,139200119571528988584790371576309340582⟩,
  ⟨34030620926464040179965286812154736223513471323305371690,125955997039481010690804544074351070526⟩,
  ⟨7445354143681469892203734882464010159704048936160162830,115485107633630251529447741637107732880⟩,
  ⟨-36543923592226056893673753712092190861735678056776745490,106281964629254598865686941620905675168⟩,
  ⟨40652302644296537215042245183024931517670311750896445282,93921000656843513118437554608688635596⟩,
  ⟨-23698276958107435633229534432443003631552966580287612876,79321702566633297667787014950699016900⟩,
  ⟨-154450108922234951812481795178716423814975708903633868,67583854829285529487792730554253227542⟩,
  ⟨16953613672039621804321772332029596278753333889295783850,58578386991444287444600569971695613704⟩,
  ⟨-20392137784943418080919232515612879025021023788258709826,49536312813197906569010110566724815148⟩,
  ⟨12900771951812832659877602161545445446210957841374205992,40146700896987441627344948741939131830⟩,
  ⟨-1697232690983617290726624896189865639640307001389870252,32577975658019590209302985511618635622⟩,
  ⟨-6475532524762882332223901661897378795048353013610153530,27081598336791160532874757814815629164⟩,
  ⟨8655849797656348837047322483621526298845812711527438836,22240955746128527293768264127311866126⟩,
  ⟨-5892517146199391711056939142922813736772467146875487042,17563305995532819954600868660879544442⟩,
  ⟨1318799210075047531816088097024209661354439263320948692,13786673776196290234973622974254068406⟩,
  ⟨2169510426151732164613229336122901425304189353237751802,11119877858875556610933587982634894412⟩,
  ⟨-3281891953865437611770524505717436510471109425983917454,8944920312925519578432794859711124794⟩,
  ⟨2384198164910892030380573246391022667986903113717247284,6949221412931558340508164597600135476⟩,
  ⟨-691933652015718663112994099482684375134272885505581216,5329980215472435962726155130276193352⟩,
  ⟨-659903866019454129840014200383562685882481127350485940,4201343459163705895348526214085662638⟩,
  ⟨1149317572231837519611426416979015399188046396496206938,3325609773172941297208873806010466754⟩,
  ⟨-885094870998840723712621476099165967152658909060812750,2554049585810630189375700149376346982⟩,
  ⟨301948799250922439067708019712159688241450384206526932,1926266751644423719792610023892002522⟩,
  ⟨185585104012265261576437110084166655355112463440999604,1491686805447351107666591223220540702⟩,
  ⟨-379776168465336774093392242389890433794649824662268474,1165856196273383167029620422541784076⟩,
  ⟨308421130885850727793858115098719600848266027815232190,887821395618477757551952348524736218⟩,
  ⟨-117858305861171166081137228598133407397510264787572608,661222395302280721951567146372482140⟩,
  ⟨-48614332231610844251167768389773249966341503935817468,504932137077378232629008144929244616⟩])
private theorem v3OK : drive (row iv) v3Ks v2T = v3T := by decide +kernel
private def v4Ks : List ℤ := [-44805320969, -8702521822, 12425354877, 14477568414]
private def v4T : RowPair := ([
  ⟨-4833719896700000000000000000000000000000000000000000000,60⟩,
  ⟨-3633204789347067645066581833680000000000000000000000000,394745456860000000000000000000000490⟩,
  ⟨136332891696334054157904688525017256384092833629000000,968919998516179004374963365473002414⟩,
  ⟨664027856727950375291582303965870221141540810842734312,2309319484369703767423017552146659480⟩,
  ⟨-5829913268381988503088876017681534571114685686002505096,6120518957593261547172173983230684736⟩,
  ⟨8721039712299464400464061423137500997114734815039875148,12343114849663941932196546296180605794⟩,
  ⟨25037970406820544356272234984301973111517439366468677950,33876045834558745041167994981781917636⟩,
  ⟨-77362577452543860806849406281527687936954564983536143250,71902916368585776931540988238022973738⟩,
  ⟨20414967776775671824229949072660251472178681702699211972,144436276018182222047148741860149959940⟩,
  ⟨209764719605395102431501396280609916100516246330418378418,308876325229858246921084852761505811470⟩,
  ⟨-372214871848940830787228511469418569712468325632365782052,544700628907172695704898064644700759748⟩,
  ⟨77365772947145924815216721165876179499012665821654174402,922165670638618134822818875844480150082⟩,
  ⟨658120371987836525443575275325216289161133905960459183224,1569119969934810130425977404377807893874⟩,
  ⟨-1149521630777856493816817908207623497099936279120341475658,2383020397388426447430747454821516653746⟩,
  ⟨606856554042990554273010344228771991328410444168243605318,3380989644850073937325405586568254315426⟩,
  ⟨925041367713330739049145285692458327507039206710395569196,4819809792263969732716628682859993909996⟩,
  ⟨-2298872434393862920117549679687502191168354303305976466640,6484952776704831717640295498169611959940⟩,
  ⟨2136855363466199495772964992529841078468237418048027790524,8103712001391330848009345903128868277380⟩,
  ⟨-125936661526926303029683388141773167816896407484098969008,9911231683506211598116827060438017078364⟩,
  ⟨-2494548703096519578731582581657621254494260125773291120674,11960365237550237487314429701525577685418⟩,
  ⟨3786466188662084231304782242634214321085670213377867668988,13720382826158329331148898516362455627314⟩,
  ⟨-2628749224016828355967711240783036189286015069825574961904,14990768755493098568359808600659383505260⟩,
  ⟨-365748285056562126255864066865882937592513452488593656812,16219838156865547897686294807089846047610⟩,
  ⟨3266778577298018045784564566342926355669280390871050882960,17330519596368772747230044142916975052476⟩,
  ⟨-4211525210375480153193551246702520152016129259658849371922,17806432688152044289760886548036044274492⟩,
  ⟨2675059573061442128330554879953648778650929388333440684088,17624589546918690597981455046111349986218⟩,
  ⟨272278517554146194380924629271413472555040059717743020142,17354105198930089672212362195339916144014⟩,
  ⟨-2794209180000253707419705971774854550667053216251541673748,16987748005376486909632661512882883818026⟩,
  ⟨3515096640500085154853060117766253719513758101650799982072,16158976867322542050407457077287465059822⟩,
  ⟨-2288396515508761740699155639680020606578607127988431480104,14890519951056235886580614687775806027138⟩,
  ⟨92054845542671272472605628484426020666906621518561273734,13660974223483931881069639752591380244268⟩,
  ⟨1731192068228492568103997003633544107632197925733644660112,12547932905963361831953206251125905059748⟩,
  ⟨-2303098538424065630967867485348727905215024218662226546162,11305444991675311825496872372308811040768⟩,
  ⟨1601791906206642717688941247334817469204986430134086241948,9903591610204324555207994788030955780834⟩,
  ⟨-283400280308069722551887638128218727052988597216682834070,8622680761113607781503170866741474523786⟩,
  ⟨-832157481730480454953041111002598405977673074899138047112,7556290528593354262769500797324046471652⟩,
  ⟨1238915855796228050354031642861511446055878624510536851136,6548272113917916838150888280520365220854⟩,
  ⟨-929346897450116032156727778903207587748467376737833356428,5537107446595919526563631390860498278558⟩,
  ⟨262124879712877510783483514932944890280892911263632630150,4638677413896366597767718499525048995518⟩,
  ⟨327457084070370440492971967578065722699523424468521219370,3922086972315364342722512707244919979226⟩,
  ⟨-573611823254924625231210885711969312191040852800192254342,3300750044768804385028201708670323488442⟩,
  ⟨464313361855320412573542845343775272439397547556302595798,2721045205984359974063403893242228551994⟩,
  ⟨-168246879260861980522421430601062510984689432901457964076,2215365014419975605081222523429114131826⟩,
  ⟨-108217300520631973456694097825308466923460957748635740776,1822029844299959120578770340517609143954⟩,
  ⟨237148101359860880383513278514743613805658834140743667062,1498946814584176306341193543362269666620⟩,
  ⟨-206889798249694053837490917216357674429980377935541287266,1212456963862093622220577179161973682442⟩,
  ⟨88184794688464935821588834627983495230839540768768853800,966645079356537186362229499360489944330⟩,
  ⟨29703222994532137234046012529244055445988968418282215960,777733435918844990347449815090472208058⟩], [
  ⟨-2084765492100000000000000000000000000000000000000000000,60⟩,
  ⟨-645998570973547031242649572320000000000000000000000000,176610451240000000000000000000000414⟩,
  ⟨711792731308823334410369997091660301072248494240000000,700546670239556199248664036628002272⟩,
  ⟨-1109662354036213556875255666998965158066533868759534140,1827373765113495464623759885258971490⟩,
  ⟨1413026246715902190921757969926596693237734044659275696,3702883374935190043820880515257721500⟩,
  ⟨11016001784913229638957687619756645196611508010296756436,10584449666691812573165410072857450294⟩,
  ⟨-23604130116024803444048728364896392493359109189981291320,21285802764350790665674756557335539194⟩,
  ⟨-13886750936165012847740484878933546460768064033812085198,49222099031950477087061057394962863190⟩,
  ⟨101644276297876618453852150925701741741454420162608311180,105798870566678611465448125756548656950⟩,
  ⟨-111740101992759491605513677877222513590679251767692892924,185195971169983958773981824071513735790⟩,
  ⟨-82667841346999477758455915648183471433697490537214812248,343146297204701825192484978911035303640⟩,
  ⟨367820897760657114176116953170994429013013144259912635196,588411647839210815826711886147550799488⟩,
  ⟨-395886009345219182824511498318187668220426512616675727022,883370795210278968626387350644153259688⟩,
  ⟨-52626517182620686260438030565416818093320869343886905106,1314597394891479622991920026270540294570⟩,
  ⟨723211782448150711750281736536556581722413274970657158838,1904181652246056825480026050852928280452⟩,
  ⟨-1003993407030726458942585922137345730427095797971686330542,2520426104007144549931240802556906559670⟩,
  ⟨475135320021432834854986996251995568363163892172577588888,3158884812416762742618195423021127143560⟩,
  ⟨627781436129275803641753706997423840747549457827278691690,3957965250751972883614313975642951504770⟩,
  ⟨-1514095064994911354788343705192815049059509135413122943552,4748956089882182788724586803051888206270⟩,
  ⟨1453348419558053724840771800520122112789362763416851459464,5341899612159372955622695196681394558560⟩,
  ⟨-379265760206452639482411818041958697334967725378796913148,5853790174378357094628371746632392165170⟩,
  ⟨-1028778067886720402991660671341348128123844874258344721568,6392397608147974446408318477547633184030⟩,
  ⟨1842139931577887032375390209662322957257208936654345888406,6745569409671450436322998539427355266084⟩,
  ⟨-1547055550805332225381970137131224943703815393647854599394,6780219099947787709405330191313612335240⟩,
  ⟨372720830457917347367639510165848181984085432828686459550,6694514606680905919659504451608428767546⟩,
  ⟨918549367169038554151935308391730766958396461115725656976,6619672981985659247226669571431951284836⟩,
  ⟨-1571606182264398693700367790558872440114133459738790916226,6397189668057254495389658582201269031242⟩,
  ⟨1303293630439504090795689282680776013120217616660898939936,5946548793105938033357375197885971341342⟩,
  ⟨-402057145887310959259728836009241674233322694741373994066,5434204622743644382857830561440536298594⟩,
  ⟨-537570245240252680361516296026035018752098223851413397142,5001697564458596351464556260678035441110⟩,
  ⟨1013041737286174854873664911179677391850716965331909633684,4547645069516840316268243817972840428198⟩,
  ⟨-877422716112559598072339958593089019704569873274417952962,4007264077493935227689553083882783499654⟩,
  ⟨342160413441300301793357588062599788039725503267751179568,3463812414216601635754798241976999487050⟩,
  ⟨222205785166033106058433451323585614808535900595601259964,3025503873949811836507164056319573226362⟩,
  ⟨-524404965296285535898987761826796913328472903219231281600,2634228694656092492418000149816427277090⟩,
  ⟨485989506138034510059566608250640513082659763203720504390,2237555788653622231897766922963886368128⟩,
  ⟨-224119256109894790360002301579451100465930110899936382250,1861479299741012096510770950324438647596⟩,
  ⟨-65109986359854821840062228039040900480769116075797879200,1563107341747060554839951472033363382278⟩,
  ⟨231049662066027252886924221354347455426626933436222285610,1317175082748439081779249268721274917878⟩,
  ⟨-231687769529119503877744513864426706874902659119823045280,1089463762747217356635700864676928681198⟩,
  ⟨120836882796981776106663369161745666809151266357175757636,882486788087154229421559544054304897370⟩,
  ⟨10040595762370579992421404293370294661271138794332861368,719255121017610707281057088564837033148⟩,
  ⟨-90347232871517180707497860670738255772132058475908132822,590885829926229511138206845756934059222⟩,
  ⟨98706007270652736812791519953995103674357834209522607840,479127070298552386324535672742378682844⟩,
  ⟨-56664983505161385863004506912557867635153823570513013226,380644186670019341397817697777425337894⟩,
  ⟨2872586028133490736929121943086596067032368581554861722,303233801916952718681821423793640494504⟩,
  ⟨32250418911160767872334305772049467025238464028523424992,244123962511328172610578985005628821582⟩,
  ⟨-38618610281541286122300351313073630156136949738449283340,194910739940582325399606608213095572190⟩])
private theorem v4OK : drive (row iv) v4Ks v3T = v4T := by decide +kernel
private def v5Ks : List ℤ := [283709618011, 128782815275, -15699059792, -64680370667]
private def v5T : RowPair := ([
  ⟨25107147883600000000000000000000000000000000000000000000,72⟩,
  ⟨23925841927886855229219754250190000000000000000000000000,2559227924530000000000000000000000680⟩,
  ⟨5675146591751694175140239867052457602536785145114000000,5664613056765287903334098399592003908⟩,
  ⟨-4448794088493322155185007832187097267525718582035970624,11343309308651929976657164109288754618⟩,
  ⟨-13739104123399266692456298348513479935249425242103273698,25774101523068433516543311560050328004⟩,
  ⟨17983198629979706611344022056125349791619459790752838728,52690636167924674768415172078410008070⟩,
  ⟨82534076336540327387262744642394457422851925884363458426,136720465938027664627153680829277461316⟩,
  ⟨-232723751772492086783206178579504764671928103646269743966,292425474786623144000711841749211182816⟩,
  ⟨-68868483576919743527587550469371898881713318277758307498,665923195229616001087011469994294267216⟩,
  ⟨1073165612862233837709415961858786818667607392774266962074,1520805971562946537526059188608671398622⟩,
  ⟨-1418771293475471108101751425054594889669023265759103800402,2906370965576026529627147261685923382634⟩,
  ⟨-1056179886803674893693131340826055958450264216877457386884,5837128448725882597399201296941746950070⟩,
  ⟨5468564411547248968255953307485081988741497764203881976814,11003963789504281075308565970552298522190⟩,
  ⟨-6020263964477921395785617145741889270250462192118297498090,18489722768616591308990280913077896834244⟩,
  ⟨-2561298963851707982506056475870566321206487504963508436664,31113524591951729318256840463307383056782⟩,
  ⟨16114500603157307072964207673687549472194768334735820515072,50350113207423510372550454711255013094328⟩,
  ⟨-20307628672697610346158392305068511984036686443037455013836,74926987546967863095105364186317488647984⟩,
  ⟨3462930758129213715887018806540112331692518023249945660146,108215382467144985196999068740702478986426⟩,
  ⟨27765560472785716636983864141702974913114397768740097452258,154058413939997970634893291082590443851328⟩,
  ⟨-47843635629988777560762674392555257391500810057550109459126,207317411626781164059162764055119522757842⟩,
  ⟨32359140541493324022647872864651695269950338273636326856374,265627337798939451345135826064382394770572⟩,
  ⟨17350068326904335867712981894315845040376498214008946743132,336744417546288277065829214549541844960122⟩,
  ⟨-68743742512940082626411603063528307118097567476166743058390,415495356931764232114828370966345133226336⟩,
  ⟨80341751176048215986836175329927155465110548866299911823176,490179330897193123628483134649433950623972⟩,
  ⟨-35242900079694762702587046904191831083095078779458932134262,560806664376912066068106077508125185092130⟩,
  ⟨-42034794866280767834640718192662705889572631913555847441002,636017692350515401004936495853170087212932⟩,
  ⟨100547561921076440669948036770525241868026182649647257333694,703940476186499366648450861282507923545466⟩,
  ⟨-99075521630722062823827277991126639009158056921369569724604,752182341532118291891610338899490453649794⟩,
  ⟨35912555571587497332047918296644004054532364327397227196020,786278013418362349866781044732336628656558⟩,
  ⟨49772730417309614672484382619930915297121434396676681042274,816681229357822257472654114681590379964152⟩,
  ⟨-105022945427144979844925696547454589689736774201020030380190,832618486414491072647876116158373639551300⟩,
  ⟨98140792600282417195406612514411266731527469725712953215260,825326526706646436042154050992841389726210⟩,
  ⟨-37305790849841938041576295837712080514646130293799283954622,803316536018569734376314819036909990008902⟩,
  ⟨-38006739888274513551493229253232998232915338442155485414288,779432405402357275451502531138992896741696⟩,
  ⟨84220990351069364866297324264577455882512121567160194223156,746759156831667123498296421485854452091250⟩,
  ⟨-79912114415078639916290989433662107781705338519436333179352,699408537660057515322801554185546999976710⟩,
  ⟨35025383281159993293696472665010943664406534080140257498448,644032104159416774526211701794949188465398⟩,
  ⟨19812763265596296192370625314437894986744361633090687454984,592737083107115081061746231014702888967380⟩,
  ⟨-54077775539086795952397768243825516681991340420249849777276,541623539498687089209221692463739249995778⟩,
  ⟨54171988612647455055231013328158729981466888012932122767056,486059609807864335440833987134037480102854⟩,
  ⟨-27380470029308806729119018711536807448175030248547572619442,429294864281848334745838986600973699105558⟩,
  ⟨-6571387951500943622478600443221799904385800678959410160132,379008346595176296493047307859823156240298⟩,
  ⟨28861388686466343432473366031606609810937029724218886666606,333718050591564489590395129016613889406460⟩,
  ⟨-31274550869630331287919711560717277597924435994871185772742,289823132347716718153176082871987353036190⟩,
  ⟨17834869553743004521420751671856183383107340017404450566832,247967490873141926483634495384373484527642⟩,
  ⟨474564942010134156950024924521200046929449638488683091578,211888093449880347915511449732492512748492⟩,
  ⟨-13248192423983562146832734002455020102371421549698501897380,181153021574965723069855310429272666690118⟩,
  ⟨15820223472398411579868250844749726117052629287615441772574,153364772870056651073261347671988274110922⟩], [
  ⟨17261553102100000000000000000000000000000000000000000000,72⟩,
  ⟨9664101696096046403190200750300000000000000000000000000,986363832660000000000000000000000590⟩,
  ⟨-2297269605018797612366903623096375306135571662530000000,3226825353325813341251126893650003738⟩,
  ⟨-6188548071336015903888962827689880838465200122593900562,7990282108645995429734140486178425866⟩,
  ⟨2558002833285073059946725290015950686191767293190767208,16781413141954880995497390819813905492⟩,
  ⟨29940650026335676552590350182426650609953926496406250896,41728545285529064862202072314888286482⟩,
  ⟨-60163671838009664245473934673200340672546947333942418092,85191124818400041604827448802001339886⟩,
  ⟨-88830203718290461428818287233284978968066909306151236350,215177208671250518768667647205362471900⟩,
  ⟨416931840517447598345167628122463568297179778868655248734,482019911585094384825316890239958660312⟩,
  ⟨-290329869314519920634944534686723072918682978552081025598,947161204705203554923136457027232147442⟩,
  ⟨-924352539749594719748443537883447527719449000026979617726,2050214709671038896607961183931172186602⟩,
  ⟨2263380329808182114796802129544189905705298024687840668480,3828429665276709292628552611472722664278⟩,
  ⟨-1183543223923336662272458793578299549706698708834264993904,6610244034581406123557155869302798771714⟩,
  ⟨-3306918559861541491484606219355324012710851446504437223520,11671379231859836862648230880622706708634⟩,
  ⟨7596139105559874742850851899166768762800148209216611379028,18828175864514460843902679296103340487798⟩,
  ⟨-5481166417222227768397206725569064825652836611477248846348,28161282969108860474250252342605693564226⟩,
  ⟨-4957794949399873179196288133560829565544359064213206347252,42124955378930533921241836088599546849806⟩,
  ⟨16667480111667427601172678644690535183771599118570991305648,60191199754659178485380787398742596110230⟩,
  ⟨-17778343735592573779274138187915564196596869519347105893012,80313997279506906327746748240573265770234⟩,
  ⟨2582920758023678405603690533164894946935728878250207762374,104448357467516422962675081347349485700838⟩,
  ⟨20788143790134832175446508422197722171505344399334921220504,133890759225832949757291555332209903890908⟩,
  ⟨-34507622599883188688392567021333746063654067632730928365158,163861117265591597809654870149773305746988⟩,
  ⟨24985293589053633997355514190802024062572343687556635855584,191789153613219728328576142464090712997276⟩,
  ⟨4905449153477517769694660024912528898994659104718157920348,221530608480854064389945956129357394001386⟩,
  ⟨-36122923281260075728826706439327030482878093918719982697918,251450023547189937220950604211750387175292⟩,
  ⟨46777309431063020804960708802200981434785892898228731085138,274958628191387042458969649708796761766406⟩,
  ⟨-28217557689478718029533564667787707626644789076602520601404,290966542375526210318068907868355613662936⟩,
  ⟨-8488470564151511814218138006834490967827542009221167692824,305455806632128835179911080048383199199456⟩,
  ⟨40288014911510456348124800500855938805228584251479699792268,316364452378700241807039126165791840801730⟩,
  ⟨-47901273070192719174943883757016778581378463289518627714434,318214052173127684168964642143723365032676⟩,
  ⟨28094609051459378525595354846175384438354784603070320451710,311708952153670932987155320080021827617670⟩,
  ⟨5539172441956695552436189752025976867860816165129793191042,303691896827520836978872039946669757382118⟩,
  ⟨-32600210201337608883149299366933337834861015657668534326760,293571400988115579729997549366119803139426⟩,
  ⟨38931274193660849936489018444954167699266472987215660396592,277509565570095185119693758376600128898648⟩,
  ⟨-24073260043487894173734554668645847251359624936488069527818,256398849603107954932364376401067613545322⟩,
  ⟨-593098026246728919887650135433186406955757786936144987500,235818153867111448514434694634933341315800⟩,
  ⟨20315151714162525934306904942927469305473919750835719739844,216312004929392278154902682175259707825528⟩,
  ⟨-25812786403385590816956459474349600832410801737007498924146,195259421624535321182013576336995155268672⟩,
  ⟨17271904848512489263921498697135661467417515297765481615072,172694037222134577245333565655762007738670⟩,
  ⟨-2213322666716019462171167663142411259641934669269289514500,151938537555280137678241628494559467295560⟩,
  ⟨-10199898650730656761673899336067078760719408363630773986992,133842468374288813537732256854421038855014⟩,
  ⟨14408636126142186143823517006225310235415645110527826026858,116666119670365071764256865059992264906674⟩,
  ⟨-10471683261719049152480279189807314236395166047947128436640,99862639229098887627540339588350777593818⟩,
  ⟨2568482039048751338497041010800492937134918221476906203168,84905017699514585890312920193069226067408⟩,
  ⟨4275741456416261654631526225116499793948999635580410464462,72455405546915377821293827694736917569114⟩,
  ⟨-7004566008185388008202167108427234989333812335921472411904,61464619221798707994704376731007248947634⟩,
  ⟨5519296801976233689200464475487663250441006618119170379594,51334797207286218784067154575884418503708⟩,
  ⟨-1849019396603082711084118644883895908548631392532128501310,42504700151017371184523260066989474391812⟩])
private theorem v5OK : drive (row iv) v5Ks v4T = v5T := by decide +kernel
private def v6Ks : List ℤ := [-1348413499549, -1321520227944, -391429108873, 200853298927]
private def v6T : RowPair := ([
  ⟨-70591291184000000000000000000000000000000000000000000000,84⟩,
  ⟨-151526027961280368208908444248970000000000000000000000000,16339185562090000000000000000000000900⟩,
  ⟨-67552107762545230379461394447381131106550338813527000000,42281634942903515201764871735579005916⟩,
  ⟨23184394987376175924446128360975881508125189910870767538,67446803177735339095116163594330607502⟩,
  ⟨-4662293075055877850748149851387019670091879413416064520,129085838326991138326769716029266086306⟩,
  ⟨25321305331790644917940990463347117992978477397554035260,255131563857951203251146493751103865788⟩,
  ⟨215435447325468306657200802803647192972453345816027781120,581925601663182409151479318116600622980⟩,
  ⟨-581874471185272004921752208980805640990708448014872164416,1209406496066859921699552907993376732804⟩,
  ⟨-560785430579759443300023241806748633653057620716607081198,2833040116833566408809566454233038047618⟩,
  ⟨4006972361520617763578429883893105051707338390862786047076,6501845985331626664355545541136194660510⟩,
  ⟨-3769532294981824732370301396151016237897305732480408916586,13308373705476394102958681973135250213618⟩,
  ⟨-9503993749337038319888492350872235061792561284092966602880,29766825479537291569763507692906289287748⟩,
  ⟨27887544709349202128007368291183525566581592900075687564522,59633517437827195355486740691971481428206⟩,
  ⟨-15992394786264658968233635638123988129000402316332928080374,111382947078695834523816126297686654240588⟩,
  ⟨-50000231112034318652675847677882635752984732539713475824298,212697634718286570340937027657054004658848⟩,
  ⟨119415794274865382795697538942535138456281729512628071523590,373801230021801216050347044590711355079206⟩,
  ⟨-76860133589961712985836293802390797102998606700689547456308,617504646922124775965360620420477757947462⟩,
  ⟨-129341712025710043890744874885206030176461304448840972989190,1020495820160618553842386760326185710538792⟩,
  ⟨356004478192905325991460549948861315353757910272519632034324,1600577800741976910811825387301695491453146⟩,
  ⟨-322710222156736426342253951681679330214099344699472337593338,2369493313617682988122568644347389050689826⟩,
  ⟨-113342564887048941896930798467468783802457229840473217900158,3453339147354829222881423540560174277407578⟩,
  ⟨708883030623033053719272075135439340947201372712607362515624,4895965369613593988439874491174254234829802⟩,
  ⟨-921776078448349551755098422648233774158636317041190248871860,6618453201569300674454325506777186292924798⟩,
  ⟨360826136308316229110966547348448441529419416222172863572738,8678688163229237328830909821950213498208052⟩,
  ⟨765799599831756036614238882221349057666650996311694031810452,11219504768136373725827968900158838764850380⟩,
  ⟨-1659440495477473617263693075323362978265610741786281065925690,14060071833584646085409507459468053344814236⟩,
  ⟨1496281476055340145235072775254281890803697266527177727942038,16998301782692890949739736672826153660219058⟩,
  ⟨-136105996099261174588574539732026725796952086097544790523652,20164137924326219931587200425882458214412550⟩,
  ⟨-1630842361336875048578908778267295127583304299123081239157830,23560319865605074157981472431687918512971530⟩,
  ⟨2570046208988679321558176037986511784508397740887053053923206,26792864691408660953072337182947251934904128⟩,
  ⟨-1897344457551871631700680958692231785777276979307750084872962,29643477023471056651791007098299382448991144⟩,
  ⟨-97058798463295782208416517244508598529620468748371212638574,32346160994578438433966039263182961000786726⟩,
  ⟨2187422101341359287679814230100363678000044584645062773827520,34836678355702853537851492737798504400153594⟩,
  ⟨-3030246963565808786558987947141292606513893015377933128079862,36693990017240231641093946115882433906626088⟩,
  ⟨2072115222611177478638856901488396997714681321772917835643198,37803338277898609555370520756966626249158126⟩,
  ⟨92486216753139693841349689441861854406235846803437780915328,38529336947181312603819016157068950386915720⟩,
  ⟨-2138072895396532156248637217020560378615955928953165667262212,38880609582784200515450226085020367665677360⟩,
  ⟨2877490828645256859392588178179167450553819576302881290234738,38547752441808415551085478090212836572321660⟩,
  ⟨-1981723096620291372764631451060363794914658219349959257586756,37511696738336900782707187589015967648124450⟩,
  ⟨102647274770420246154268578568817977144280902616732427366202,36178517271218750093433566522429284857105142⟩,
  ⟨1615145287752904960443774936710862062309789043940822389260606,34657770694010062059298520097646064617955250⟩,
  ⟨-2258846544934792452869304276114108154883866985002377718772648,32753463946252433147914806946992073914803226⟩,
  ⟨1637589753125262239644197740281105135270543724801808746040090,30460788523233563375302790741978248431382092⟩,
  ⟨-281008115948878943486272731151749041597939224177575172241596,28101013474933221876832368443314490305895832⟩,
  ⟨-973657449624464376575892090788530151103448606690108273603562,25820095315937134020961426178053927067102754⟩,
  ⟨1495594842189138967216849181549270176832184406170723468153604,23489577474836410599057615644783116912726668⟩,
  ⟨-1163346136244409724562175576496214962955440334745327707614728,21075510093643729519189069068259424551225862⟩,
  ⟨327207176349150525629944966158041237884341390627740228856204,18759209943863806408656997514160002450815896⟩], [
  ⟨-134975799585000000000000000000000000000000000000000000000,84⟩,
  ⟨-104109027423485383211324813902150000000000000000000000000,9922084498110000000000000000000000794⟩,
  ⟨-1759626704318675786123513801239083776235218857422000000,18996874466632369366954366856566005718⟩,
  ⟨22439982476091916905730712421794281247738697122396027144,40904224022134420353010006026287227764⟩,
  ⟨4669391297632512328594473528576102105951804498117825024,84981270724389153981329731816620312286⟩,
  ⟨61364663230752147998115157955967951314085308949481202398,183390465983624108681068803130841948498⟩,
  ⟨-130395159928527687468920208073344370511441512722700047780,367435186231844352166220446101332823034⟩,
  ⟨-335260441459171243801740301056768664024613513065589999592,892973920573437249830049742713344340922⟩,
  ⟨1321953501255490381178253264984245401721207310617070768286,1978657546434705614030935591591495980348⟩,
  ⟨-344240002381826390260066420710155066337009824296651647014,4270321865194218827453823473309310689234⟩,
  ⟨-5070959445653284355922345448400879580605117571939540642816,9882200285743119075885935372721236405750⟩,
  ⟨9263302855977514792340732424917207540222336868874825095198,19560033031710986145129567316771047747508⟩,
  ⟨1521273969033900023096459885364255240988371398123318838362,38834116375581793927744483924709105934296⟩,
  ⟨-28832560568544888835764306392971721875673246882186035621842,75686644960714035295589305165743141498570⟩,
  ⟨41980125935107189994436666418593182293086561272245914859172,132525343318460671016214857644206258995848⟩,
  ⟨1027555522676428725223119097712029564096001352624088940006,227692597468181073401433160733199799305344⟩,
  ⟨-92554050835007892623241502243904936203967897891654221217984,383439922320821784797590141719935208562938⟩,
  ⟨144258517609198945756732934945958410520606953542901287382788,599498518400898542174107056812882566182380⟩,
  ⟨-53190881501253651898902841908404238533757004249887785105122,901506549675193504718863994349878748186652⟩,
  ⟨-171394935223408424539785704759144651047488744799072881363928,1340459692485863238552743122861124839268138⟩,
  ⟨355739696257874148114162221014525200873451950694353570130036,1899121793543150989898857814425555971788774⟩,
  ⟨-280110715604901549015056481853790518189975155865640280622210,2566130947673508974815758358641655429208452⟩,
  ⟨-103898079574185292123980992217699079284877199356236217712660,3415067891676140920649636755607155152357798⟩,
  ⟨561029521474664315549261201016676329407172031532160342603534,4432403260440804314504614080872356655457278⟩,
  ⟨-709161782901476723931747508696871679539592840970624425965806,5522197561593552913860280449967921864140234⟩,
  ⟨329321524332857158375746117207433379870921964009820740684724,6677538650287144345260546217148883891971522⟩,
  ⟨406609162252385432257057346738904447905607548422723445555378,7978016102663745396438876814427615398396914⟩,
  ⟨-1006518003531929743837191752781564471173461377620967813088542,9298167538225730628280301025382975190974028⟩,
  ⟨1003779272797097404772110763817911725685940754398175974533582,10489125859350598847974666252100421462446842⟩,
  ⟨-319396794837160430998999533316654959046531726723291572632790,11591308966725077666000362220095174314875148⟩,
  ⟨-646006306033042828298536493190312034132580024292549191285918,12673668538339235729580884447813091014938904⟩,
  ⟨1272132385793985598938430542239156918238775604311420454531740,13574033482163548645054045848252864394782822⟩,
  ⟨-1143569078732198938942795461756740490493204331667322801516542,14161917281840295619704452134428113117692502⟩,
  ⟨331539862021172025439723227888820330162390724049058798703700,14540557080134474279713310078364127212024848⟩,
  ⟨661225265418315634283072715538757602478660461696941775999128,14811580215198095204351498064542126785952510⟩,
  ⟨-1239248110044251916412404519590795625892116944198730520139934,14848113769773448341105825548458714022005216⟩,
  ⟨1092231885602686141483727216687768041020831382602311839334740,14568622096711775844988422589485239730218750⟩,
  ⟨-362453131181561601070125205438927370386512034997099895417014,14098508138259570390880344683117671196916552⟩,
  ⟨-484371073255889955456936515852570487834043869753766661081450,13574227621300464726218752152069076904861294⟩,
  ⟨969911867346332057608236470047518469719923444213342237173782,12918788142347668470878296635907711352068692⟩,
  ⟨-881362592192715678883599703726343121660463015233440683266308,12079966125594705644268137809880421933028406⟩,
  ⟨353821478615672013517205887098237494606865175238317179082186,11151819915176108236188388678295636725562142⟩,
  ⟨261137204350310789764971155788037929979787816316654522021166,10265451729597385635737870926985179346509238⟩,
  ⟨-627490331972999829383727873568163672740846614168961271172590,9377461429368913559209071197941802645424714⟩,
  ⟨605352607502216003916052526795718805360092438744747932612248,8443890888944220355694140381933227290806452⟩,
  ⟨-287426345585100137546309330502239290891324897497986583680818,7511047336445084134217191225100125890452498⟩,
  ⟨-99586642659364846282577906733872208278016589826819657682986,6668242659796672306151780768221593299477896⟩,
  ⟨344729546667887345823202797906598845611028852616993617200570,5894235260030028986775393264133911763251224⟩])
private theorem v6OK : drive (row iv) v6Ks v5T = v6T := by decide +kernel
private def v7Ks : List ℤ := [-18925211664751, 9829739542600, 7879530184060, 1659949088061]
private def v7T : RowPair := ([
  ⟨-2751065476065100000000000000000000000000000000000000000000,96⟩,
  ⟨333619666586237517657969922869610000000000000000000000000,114636580988090000000000000000000001152⟩,
  ⟨1045459775800859075989049411845728201157240291781423000000,353299151219642224534540209309603008522⟩,
  ⟨-30411972543720333586437248368947210676459714586417954202,604383558664604650016587580827050792404⟩,
  ⟨-354936988237751689532172795343596578357841745714115631536,937767947743211145091708998718063095044⟩,
  ⟨132762092775597402541927748400732522529511299452005225004,1548256052921586136364860418933695025986⟩,
  ⟨541481686375510621679390391868657189805715351428194239330,2946943473600334475334769521662057590752⟩,
  ⟨-1315272058901533262902301555749878842136930540441668936164,5698136837801608631949074567370600440576⟩,
  ⟨-2225725681001943576662406449340842717087637128322327527288,12465300384900877094223184710537532005012⟩,
  ⟨12188613350158792626925386416986695693640149850234762497848,27233867520283002801733389526214868586730⟩,
  ⟨-6783462616356612900007291555183951620334531624130283276754,57709743669168322556038272990548270542748⟩,
  ⟨-47508784213523772126823716074015573842455883751628028267602,133880542237351703000071298121780483713022⟩,
  ⟨104963773578807455374045215724116191390465979267949041325738,277613034028969165788811381320585849901732⟩,
  ⟨4350030888766021933121528328565124900631716199554531582930,572736714267074759341569468705942146855458⟩,
  ⟨-352460019048717391085832234259439862812937037409091456666572,1177131048254042658732849272966431934526742⟩,
  ⟨560200462820888324992047488285787571205887519704939926759746,2206869589767650513655803286240861998033884⟩,
  ⟨50519944370355220617566106268562165016096767634654043549566,4073935350875787981045752717309857513840620⟩,
  ⟨-1490264650702568928223204313383804597536608136560223871408466,7368924112630127601315501824291578096991256⟩,
  ⟨2292864764263307132342199842377035196638887485517541275769618,12455941028326857650275781313282973929496690⟩,
  ⟨-445344334135165307170570440808155376626331394861843869750114,20452611370671547240158208757628396408426658⟩,
  ⟨-3984209725439590893086971609441738519910553489968854050821870,33036250211002725955600199058539902325935462⟩,
  ⟨7232064180300886685424998170119206936501831327352272905411582,50816437682939765306137795669017134459425686⟩,
  ⟨-4206174240881008940138187810354695148349626717008449624252180,75256682780738000836805154251796316890827630⟩,
  ⟨-5945544593649689668850216843056861698211985418046254557513822,109925828139601354489595497411726685239226952⟩,
  ⟨16354764788832487828654366400841222704198672643062782427124140,155442663560057804862915046312448564246570014⟩,
  ⟨-16150055836038498919662948809164023367002523147850884733877438,211647847127732581242192831508092774451146632⟩,
  ⟨192502057946053678603578492182479337999625727636295496127318,282279209964124717591306136075305771923578616⟩,
  ⟨23377310058907381143568235204042004843329893851052710169651884,369431367140596733681187079559873992303681714⟩,
  ⟨-36211488408741487700631581152427501028570762084682353621981342,469086579397711444434970441077122785139548604⟩,
  ⟨23470255449440502141061494129881773552000716216015888652231160,579489897454900093186488004118862592227074396⟩,
  ⟨12055805294462286797734723933235162762018364343748066872646990,705429266249267765516987832765579487493780742⟩,
  ⟨-48086486838546437923313733148150432465567703374571520643432714,842269690673508048648587073072578861579296270⟩,
  ⟨57119283043254036599015289511923618962397143501020521200050110,980469562827572473540796466333057204040469680⟩,
  ⟨-27306217790771181119667553213552871367603608863035573833689858,1117703694856878152717900323850581331080397422⟩,
  ⟨-26208950664739653385080382521090996391735991174379470720827612,1258686453658444004242044620714495619669698190⟩,
  ⟨69394442082785384699701697599641856752718278788624140460863638,1393478015536546404510896176815513499674798164⟩,
  ⟨-72162320734093192319687277149753553367687375256024615173087304,1510606449064506878700260869041340411469191950⟩,
  ⟨29726526430864975991349254196875399256798783247794068398584230,1610464513279697720920444374841939055698248164⟩,
  ⟨33048390105526249389671931384974210398478455667596688107249672,1699555705418253237900924788676266581870670636⟩,
  ⟨-77599332059411215717733027205515150658993498107573488379218776,1768487083007962411998066475884716559823136580⟩,
  ⟨76770974220741571471368038974602303815989262505622936456830016,1808357936212575242904272010794909232739820782⟩,
  ⟨-31896003062047478741062828113304570719968584949760483147134070,1823369420652136490542055576310841425614073104⟩,
  ⟨-29112302437393873173117142463618462573998530460917954542726742,1823673402994491770009431537964830361567384816⟩,
  ⟨70320761656523030673267788565013575563587662096712675705840990,1803718405219660388973868360515344306467114078⟩,
  ⟨-69962157325570979456074532434318739688799325573733659860428920,1758254249420583611336915722957745926457915684⟩,
  ⟨32062494769387207644698163700026616604443416205148008029826412,1692970257294312556386595527405932952152939330⟩,
  ⟨18556620626445620795756971833938278365557906376629254113322594,1619886558002807900762508487527547361111922972⟩,
  ⟨-52954438367284259669689300290763346096666434138216311486725958,1536831674434144547562983996468262469769936756⟩], [
  ⟨682003245868900000000000000000000000000000000000000000000,96⟩,
  ⟨1078903161903234247860826265139250000000000000000000000000,102835644575510000000000000000000001030⟩,
  ⟨280507474999963927753740739896656015710744884337643000000,214007816016526787097282622429329008294⟩,
  ⟨-266147714095619075101977698892075531165543539695301746736,304185884760667778943766261874907933088⟩,
  ⟨-51578443456590587842208973671170675300097310084878042244,520510421089479873111183765149986021010⟩,
  ⟨197756349093294870444119200996387200184923293417062131702,975411438631512532649957029240055478442⟩,
  ⟨-256429457414941205516869839876021602343805168579855662818,1848915583646894911265647592885030935076⟩,
  ⟨-992753448477193349635013369776782941766962122103965254766,3978799261337167490583624820526003855578⟩,
  ⟨3520817550300733450275168933222517364543236644088090782742,8328938253403851919298856882682748150636⟩,
  ⟨812874398306972149642822974142296331308043894429806964318,18430313208506176299162122313161213736286⟩,
  ⟨-20049202412258597704775496771176153890135078265089012755804,42667285976875504914078029117581422671732⟩,
  ⟨28382708660845164404624614999763520781024407950050773492602,87895874981146963297048254696164309857432⟩,
  ⟨33634439835876753914261042599367442368840476714602824693226,192417527799657495872170909077332845096618⟩,
  ⟨-153732511332547386684679641706279849958499711631641369777556,396808134244114615738934701309957082627282⟩,
  ⟨143371965928786179049616521171955291719174943179351683307750,751916534680400183137995428005895498146666⟩,
  ⟨205564709734694632083085172743332385206928661211034722648578,1450580476348010708890549424162667899979976⟩,
  ⟨-706578740157560006905793662296445909985709373034379176259144,2639983284436418589705836942719011292357714⟩,
  ⟨645861043568450670827233019977595527730464380973925567022322,4495962632023593783803768742931921034057682⟩,
  ⟨542515204221343577691597360926842980758994316484805765130594,7612433415950758642840738895723841938197630⟩,
  ⟨-2223359730179996214402232146780203731469171044355259465057508,12396913114615042052188805743133339786617040⟩,
  ⟨2483174589693345180778889182153066996006189308476208138535754,19099539968367635950108274711174541807711828⟩,
  ⟨188652271449824777589563669187732311297048999447029416568498,28819485782873063081778108302818417915247276⟩,
  ⟨-4680337561593465035957440697919229946025630321563269939515614,42514180538588181767615172910682940257675172⟩,
  ⟨7047913821217144196590215027347880357078671187794612978679250,60072615881909402494128574519531023295713866⟩,
  ⟨-3524541641846988197877560198606712371349252502974047194876674,82199686490830652554892374529212602996921106⟩,
  ⟨-5332601554454385411856066363663188354622821664113229109092032,110811904017827487743465156982241385331717104⟩,
  ⟨13432553337443535110797323928858803013814703982986386166213480,145160581669242623158011993843468794967727472⟩,
  ⟨-13082455338943500877799511775104773753399246915503174782819242,183842860520412115610293243301100949956009572⟩,
  ⟨1638569892350880357432170545682923134140323296008886534000938,228211375835904206694009043613478887088757148⟩,
  ⟨14745390243523079614861244738097744515513811583516809364490876,278727061431037445875912363088812202016679482⟩,
  ⟨-24289533738227401771417733448989731337591054228685101306456680,331687637748350416657694532633127505009527770⟩,
  ⟨18141884404555620296726904386849428278073911259589512327110022,384647830643838639454461697592570765549188214⟩,
  ⟨2099753566061358916922126840904778858634788503915697467301408,439457822883703977511300569392453680327305414⟩,
  ⟨-24155963805787009551373495548200144820274403914585336124657656,494596229951199638773626306213394231403198908⟩,
  ⟨32998149751667470621158849018571581170470544007879193769304542,544567281201311146842252423547890912640627072⟩,
  ⟨-21443416911196248094961248107315500129316199035623498422618032,587308444409639156547125716451162666663109742⟩,
  ⟨-4348952367591022652097144820028235569110422855519627124913822,626013783188742504820650030004455579147511610⟩,
  ⟨28594614265165727048432757498479373051933765449894353815690510,658953150202011980813002959996490755302500264⟩,
  ⟨-36241521338418165733009046569518915840344580125735409423643982,681172769695655480235705756136026932497033904⟩,
  ⟨22736304583293778343658275338697157232515437241559339820534086,692135955674478453512661244372717691089219166⟩,
  ⟨3363658777812686905782990540887042563304679233010349496468206,696592648376260785075554983549061256685146550⟩,
  ⟨-26304902659762981288752214127669382214689796701622410687818644,694255186915280452444086499116127094539693902⟩,
  ⟨33198506619144505692774505665825985603588593957712219011324860,681819014438094230248988207936727390529375134⟩,
  ⟨-21510869102245256868427401967559060197584929675221989458750892,659848756169830870658951337566852355979700560⟩,
  ⟨-434952532495950150444305632373562370899134427049246107486926,633463602864188259150564999074897612190285324⟩,
  ⟨19485980519445691331103557899978459316067495587981817614560316,603762053599878846958216250845127910882268430⟩,
  ⟨-25775798121232957756517725926547482306857194189635229852806322,568780018906669480897966577858639652630396686⟩,
  ⟨17826227737915513942341315446015476511269178604841691895060518,529033111482837641662122492952307836421240920⟩])
private theorem v7OK : drive (row iv) v7Ks v6T = v7T := by decide +kernel
private def v8Ks : List ℤ := [3635410559798733, -282833330806564, -167543412442011, -72288829778350]
private def v8T : RowPair := ([
  ⟨377544331748009300000000000000000000000000000000000000000000,108⟩,
  ⟨-15532932120780835573117487822194850000000000000000000000000,2942969889053730000000000000000000001432⟩,
  ⟨-2055396870327703899821592785805518722208364855872345000000,6295792587437034478315214402097131011806⟩,
  ⟨-7504073680876055161830194494074343698025196348373269054150,9189139673830484921367687919095008821034⟩,
  ⟨2603121244938640720863758683029196229914655346067241432748,11944427366659701431769696887613367342806⟩,
  ⟨5522802912113457508404893967764486091486263484697362628722,16662820750751600641426481541729617133792⟩,
  ⟨-5754044381475687374942813419300202379809637300364288022254,24092802534950466851995290432762068335398⟩,
  ⟨1129344811102619408657466620187816078772861653195055669714,37514935035197229361970517185593661185872⟩,
  ⟨-7307474723645277592925821062502179743272449968710462875862,67469045232298039746040471851883002643054⟩,
  ⟨31021575660420036448993925740233858582219148872912306177916,129930373260925328068592570304188840389236⟩,
  ⟨-3492518864090549408269820368301196873902882165770202383784,264153817798322483490199320160186225745682⟩,
  ⟨-179808936707443340139056791841620208601067857196828894430766,586047235450752092308293722944117590550734⟩,
  ⟨315871378148596119384734202213879527291654049412438485230366,1218226901655375899872712281166064099231426⟩,
  ⟨274009250453881433145162196882796154525146425284020382345622,2661418511459840401586537770336098201957302⟩,
  ⟨-1693460915580538356144117180062223691477126944639099956657910,5663810543702893121802091973162594058747608⟩,
  ⟨1820067759160180199747177692331078014841458469930689860962392,11232253766377221281910593020904735115035566⟩,
  ⟨2462892677137978821720797448840898482124679656314217570275470,22656538373287106759534400780896802479035726⟩,
  ⟨-9446916212005149530784841944775006303283790004216267281211214,43574203427658009224356836528285895875556010⟩,
  ⟨8790866768689662987245920460646958380814312496060270724480782,79116348188805896243278841689778113029389590⟩,
  ⟨9653676637757337895629360942351460751639591486848087171322584,142959463565272781362935063355422595644858008⟩,
  ⟨-36757852621993041464264440724370860778321681567341147483740682,248541437314252002012492781407452800705777298⟩,
  ⟨38264543287980781368718525818653469462955010742170530000987740,411531421844412312093004443041544165054316462⟩,
  ⟨15742290453319133448181008983277001793857172014896899606633714,670080368136259697247090081383307208986730140⟩,
  ⟨-102315351785090407241273707439597701463489841130494797792814658,1062292720937558529962696866985183782705936462⟩,
  ⟨134605134372254040043789003124889526389967801875270158422468596,1616797272623504858463464724014155486014528846⟩,
  ⟨-29062683650976677618127985431772408173494143115684651155898830,2400468595430380092334383623789550094736190738⟩,
  ⟨-188512054823430912582759784043768058589745306704788495677392018,3499130736133203255999752261917023955770683262⟩,
  ⟨347542555920716297629786824725777596627248834809772463976981062,4942674403299916745871204107587585795864222574⟩,
  ⟨-244922097835099824558757474386425835843483113204765583372554188,6781336153754512268082850704275762797161321270⟩,
  ⟨-154226128361694967907068793399872152748216985763821012701986860,9151883737362565850757881776019902768584783124⟩,
  ⟨606620442392153540678853241162490057830189269283871454104416130,12083876597753486499949555332286705021954063098⟩,
  ⟨-717898654552330635488838204404761017291068899409180011689659374,15531052244454586981030309226255219879206951692⟩,
  ⟨258567697800343040791784543026626943625325808970039888979396396,19552362901182002147640677130935610593772990340⟩,
  ⟨576648464909275486443549787633263271263231585780286210584495694,24240339653969783451273916578886232321595136532⟩,
  ⟨-1218487487085679840734847569784394765472960120836651444665133368,29443305736983688462824939821575555675718156650⟩,
  ⟨1107951555930980978329057116596711271610401331959401945910365006,34981352103853957468067755885494009285654701298⟩,
  ⟨-152601277859423718772750264022459399704092401225180570167310216,40899173287778446117407921827864808771324328716⟩,
  ⟨-1112759804343814347955645172610769647362169473487795171648993482,47152372919889334010489516191010638606765136418⟩,
  ⟨1833694477759597631191629542886486290079839624404832701186012598,53397194597783412358773772203309935257192239068⟩,
  ⟨-1427542444274232715173717090491378685927917739895682210690256096,59377828576151469917504770691347422402206900702⟩,
  ⟨34866749746296928847795802337332243234195196817963538988076608,65164276264280308284403763519612634955970098058⟩,
  ⟨1516107236736047945713645719820963702243072682271909869217971468,70648177960045399076929591082196048678617968492⟩,
  ⟨-2234015828798009201497745457802393632972296454565161618263687298,75435123907645583498979553310682252238791455262⟩,
  ⟨1623744232966074921216602113085847086305562625041544680435441618,79323405430749545694993391371924428327407866940⟩,
  ⟨-25069005161005423537976755847858980806815968493589469317632574,82496226132004874213606939366541635903947331752⟩,
  ⟨-1600590654000374737796513924046591969912589224293331354100360850,84923987506590588611767810072223896738857949094⟩,
  ⟨2284981219519108182584039439263556114001569432539590560739787476,86313750266967792585838503423351851901795726236⟩,
  ⟨-1654563167982842211893791133279638740760660531977701999038447398,86587878756026668396045337791657865350448524214⟩], [
  ⟨-20372446856952500000000000000000000000000000000000000000000,108⟩,
  ⟨-13247855947637430426689682110505240000000000000000000000000,1778269768995620000000000000000000001298⟩,
  ⟨-6230314168556304450405910004626028603291583181877718000000,3424859102702456724936130581464164011548⟩,
  ⟨505719855082219191500299436793469100485990650768442661674,4658161985103049927174207974514090120428⟩,
  ⟨4234987884249425060309394003489378255474585072561182822374,6138313796796140653693773147491263368424⟩,
  ⟨-2634220661997008504497558148364912416713290835688170009748,8397436002353777916444906399983972262928⟩,
  ⟨126784344056039140958523051523405819085923214308661609664,12913591286437442173754791655917241743274⟩,
  ⟨-2061444636954087485032501743359805154119231961249931325328,22686286951806243426016620283245465619090⟩,
  ⟨7783509542919182867769814172286596768214939101943662288156,41937792241484504092250552426554752210532⟩,
  ⟨6741779118921243302946338679907206182418045351309522778934,85566491709385113996906168224237900538234⟩,
  ⟨-64473726812624958682940211553641836891521536219060740640436,184823783281946708409448553141850631773024⟩,
  ⟨67973724454033867030248500087859998299338753864660889628332,383000892843113788736866811001362589338226⟩,
  ⟨198938108937967579410372481918612653690610402359395762201760,867676949551896103686344118110918180749016⟩,
  ⟨-612911609218193555088016414981429190386775742896320120479060,1832874728588372057613923461686077777260896⟩,
  ⟨256391141827910378784728745189692888910185045119032273099814,3734694269887658459737725968255178002358764⟩,
  ⟨1661916375676296058591397363912459203162655851044339809499236,7760889707866080461251302323432925723173138⟩,
  ⟨-3524803648137240166725335603496110122491778816828052336604068,14937928805057718236571015352807468113091388⟩,
  ⟨1056392333125090820330591848656432194990029821670473552257072,27815335059826775997301832756090944961874000⟩,
  ⟨7554397935190624986676308624866043124130306097082962740782306,51435060245565496586112376952929568256440334⟩,
  ⟨-14936811596700104741308538993077876607909830172473512319131174,89714667035031998997227317688917343680737240⟩,
  ⟨6965380775659281603998323418714488708473088341365644215487440,150781678793611304362608739273757162381650700⟩,
  ⟨21013198269852761303178857916417688172950825988977838477216950,250340796780710538359232667745451196312392096⟩,
  ⟨-48208331050887028747811438632843145473619339021147849879075542,398592447820292707213893224536396354217538540⟩,
  ⟨36797196547179100245041827854095714807389593588021808438031888,610301964860151475559578842321310017333495458⟩,
  ⟨30122636527028055385215554204937014702696212372355024454298670,919970617232735548100743581931068158094591086⟩,
  ⟨-112902571219837147154821704267469150295447986841378527498034356,1348318621504280080658303085635152976376897202⟩,
  ⟨128114329696911415356182672821928406394633360055277231865860992,1906564686754570430315842030674442108429278516⟩,
  ⟨-19055856554709759340918803498182527045414979005996904961392608,2636887617881123293261879686948300804123939392⟩,
  ⟨-169757931685130093223894905556025099607403275469118583026695700,3581460197397241251375716055911471098645231398⟩,
  ⟨293264179690589770133791342022059702121585723054550900056664286,4729041595913165740846264633319627849548735212⟩,
  ⟨-208495785321882076823356755317722696508113746188780133894475852,6080671614680360830764570106974511204603764690⟩,
  ⟨-89713264481292955175932147715087205920341621130837816630749328,7694441582508297393629717905380243754116628280⟩,
  ⟨420277772567516854767649814131507233320035712226538802284017704,9551666101303483171297058196024388766545667052⟩,
  ⟨-521658518555658464220756064786852258584631623650138882449650500,11574862821232451620323015009211311445163266860⟩,
  ⟨252318033994403982534752559875611608245764016321875910323144346,13743576561349186904585399832374349725944795076⟩,
  ⟨268248508413354385506284629672027579065760389662374304477417144,16099246784019168805026278884524525335205620374⟩,
  ⟨-705382120829605811408448852040256766396800433373763848627101182,18532256091894076541158838158396100337000873774⟩,
  ⟨731308457710995436891299507073034900173749748466541131911335506,20905920836856553084244551155753856769264623440⟩,
  ⟨-269485860785621566896473187275396349855326807391321074457741284,23204997864585773905740631857716535766099624868⟩,
  ⟨-423426389231509912823031115792838552736466897445481222567585998,25455459315711780538715685365507313625558587146⟩,
  ⟨910713262303315994894888559650280648590474912604683048963084000,27509486469071031451220404075491941697464505700⟩,
  ⟨-864698186690907732411419840541857506888504342892434365476305756,29228907019227554783105432937284460446113772768⟩,
  ⟨290983846299242244053529814131457351480435820039002945872985548,30641762230423498757056654135916854728694861660⟩,
  ⟨468645344131007736638940022306358071181533170424302031454809402,31807803773190898287461543800692542935760956416⟩,
  ⟨-955713751501026326635337259830586608290430725134238779164653352,32609527462373250696974663005473456145998741974⟩,
  ⟨886138466530581957955661713379301191588731322249801356363229272,32956531857048122860790238111788738922322735240⟩,
  ⟨-320107435043553325686752193596837319567333037664139116046078546,32925536310340274109250555478838925639626960372⟩,
  ⟨-391917703974865187064616536944083734667234138211334521078087996,32631357756415762717799420009644636449043075026⟩])
private theorem v8OK : drive (row iv) v8Ks v7T = v8T := by decide +kernel
def vFinal : List Box := [
  ⟨20372446856952500000000000000000000000000000000000000000000,110⟩,
  ⟨253600042483725724971417294768395605000000000000000000000000,20655486356396085000000000000000000001373⟩,
  ⟨-123834350810420430876946545105565358492407019379915574500000,15513666823295762716462793034038669512500⟩,
  ⟨43188757468685728629364869730382529467159373177745334504320,13240260350520386883705585563772591675357⟩,
  ⟨-10006071704097197900111962445654022097250049979292658786329,14860603336432024329621057442785074115274⟩,
  ⟨-5555653752420427897370210617256921724624144589415471134150,20873240018821255760227866838078843211726⟩,
  ⟨12273438039611115583709663291459740481773127010158891031307,29621312543185499190791692961310915819436⟩,
  ⟨-7722058649249373354888031431700646775284564415449927852432,45696047991935105724985051316969872495289⟩,
  ⟨-4286066879095112967528809988185854139255568536425129502083,76033708512955877930767029442352024752401⟩,
  ⟨-10953299772192149742665580600294256372527794716178826712147,144308470671921918901926659515274142357872⟩,
  ⟨85076233645062296732600428309555564007875052156391194319359,295853738045607847342135810717548623552296⟩,
  ⟨-79811355960587857557795623233915038269477394360785155811891,602165941612746777397689229019950075050539⟩,
  ⟨-309309291578718059537689542582780328515286317318765730968847,1350090131903584037637789197908465679154191⟩,
  ⟨870942706518579783533258259876604057822610266973724921526426,2846881534108839649462675574365025801457956⟩,
  ⟨-202488238708293442731027368507519617453793629119995648949615,5908668390243072872736819017087306926996971⟩,
  ⟨-2792872173465571162039135333977022117131719594005302987250873,12450070650887055094908485162144628707886510⟩,
  ⟨5256938908516934887503898956726560222366309022554883636661525,24337390334736085815369332386012280900405841⟩,
  ⟨-262276497770400808868807940817238943292500648313262622282236,46656990901648392632592162197718870600837987⟩,
  ⟨-14157524671935973852648424780067392193871895225972610565254916,88254073951616955681322263465467598520390724⟩,
  ⟨23859082944246576439980356759506718393308190631569350399300504,157323645853608261554735766909416931900935527⟩,
  ⟨-4726931633558032505291329852528450768895086561559004040474160,272930910855428814083086881894399096477228056⟩,
  ⟨-46562856723105099796426685907662214373847463863062030973584401,465723023892826124481935039822035864085158186⟩,
  ⟨85637925862620529281280285097422196492263621068960866006477193,759939893243231574819484381612129464149545847⟩,
  ⟨-43421848282388364983540308694091589768072280143877171589677785,1200318497341075132377089262745816440594346074⟩,
  ⟨-96160844978765500914481585757244948969592717168476095834379394,1866307728591929321434136251597172078434273438⟩,
  ⟨234159548182193366432965650691012143929653142538442713314052533,2809140020148347695357941632652148429888793823⟩,
  ⟨-202669320008740924936300065004932200516396858940905947249257099,4089585511479242945275416508527968815625753857⟩,
  ⟨-76407591651025359510829018218980026133852756593117062172167204,5847217903544823271174567191647953943051365824⟩,
  ⟨451159279882122779301132049734849032984632542994132523251555584,8176538399873791898558214729438726893602738107⟩,
  ⟨-587176962999996548680604638834975795703448928021346371471919350,11102930593850479680268804403035444496368148988⟩,
  ⟨231148906274479414718964329808279795321758649430555664804556274,14741637164326842154197451915580240865365583851⟩,
  ⟨502540233607443970167953156880641923847215778820037794370189283,19255421958774182142059784040432109748726630742⟩,
  ⟨-1102939355652120730813215065139434509007752689067515283616323012,24595909955750666218694578552930603090511695398⟩,
  ⟨999367214482089141254702041268234908592194070721989933150227745,30685283621538975851455477830271009651839941805⟩,
  ⟨-50136117919418742676466039748716940557120470598418429197389217,37636518291129596111588835898163520256094136175⟩,
  ⟨-1221139925031289128018403345518880742552559572621466815397663815,45446943383286666841401687732432906219087599778⟩,
  ⟨1902772947785031345494915080607839423496916150482216614427880503,53800725267917531559672137399915759090504225257⟩,
  ⟨-1347578030219995724124158365198604261463585503877969614379290546,62480455301620825382420041923485218112122393107⟩,
  ⟨-275037896680342850267500246795993231934121622548716617477927016,71571500268921766136491813147649241704757003549⟩,
  ⟨1982871321656543634535597095952851441255163612463713831614360691,80833012705880636505858453861650637259323867994⟩,
  ⟨-2601680772051843656162479739998504531453131972377920968719067402,89753982357202817820856213161004386806575243148⟩,
  ⟨1589585359762541254089491156066395325342660547875646600970014598,98081754316323929403154572219380281718262836723⟩,
  ⟨530430553386951217481146251763404591722967016094702081194995843,105964128672177079480839290292840197061665001746⟩,
  ⟨-2463626537298292137352963149031153577788938679738519237406516062,113087433543919672423861235183573440118377921604⟩,
  ⟨2980023883755200402402915684407779212952719595467453010549991879,118958181381737427577770638777247246708635425279⟩,
  ⟨-1724109948690261182011571153419256995870916828510309476645503064,123455980728841113619463420338809647902378944980⟩,
  ⟨-551989010133374221138883049604925839059744262320707104772209874,126892795988469056558627138746523772091398644968⟩,
  ⟨2477947678816996322950235997709472714194934980351715670904648947,129093579183121489570903960128866352215025559065⟩]
private theorem vEnd : finishRow (row iv) v8T = vFinal := by decide +kernel
theorem vDone : ipoly iv HrBound.coeffs = readRow vFinal := by
  have hk : HrBound.coeffs = v8Ks ++ (v7Ks ++ (v6Ks ++ (v5Ks ++ (v4Ks ++ (v3Ks ++ (v2Ks ++ (v1Ks ++ (v0Ks)))))))) := by rfl
  rw [ipoly_as_drive, hk]
  simp only [drive_append, v0OK, v1OK, v2OK, v3OK, v4OK, v5OK, v6OK, v7OK, v8OK, vEnd]
#print axioms vDone
end A344388.HighMoment.Finite
end

-- HighTablesB.lean
section
namespace A344388.HighMoment.Finite
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
private def b0Ks : List ℤ := [-35072912, 43794435, 108080656, 48897420]
private def b0T : RowPair := ([
  ⟨57234760600000000000000000000000000000000000000000000,120⟩,
  ⟨-245758471047408995659614159980000000000000000000000000,21257721980000000000000000000000440⟩,
  ⟨260332331670396508549770942680557937950867237984000000,40892907033380956894707400992000878⟩,
  ⟨1176228918115922734723479710302689223195435946070696,26110590097059702668511348975795590⟩,
  ⟨-173554887780264339033180628453705291967244825322666648,27261938022253971263138267328002118⟩,
  ⟨31591567221538610019891741620363977443471230720595948,23276227166393036001844682309130398⟩,
  ⟨133058747298202659925438481814507390508221032747377768,20900819150394711301739338284803782⟩,
  ⟨-40252024328846334876034436330511140852001720101127658,20793188011414452649340751107571368⟩,
  ⟨-109091643747594727392284966456614754950839604488533328,17136075328273924793972625177605798⟩,
  ⟨42585553852483333483518343301889665130962398655499980,18829895570456617406887777914151146⟩,
  ⟨93058477924084593214933994113748647026246511101582214,14617591530027605543949375719688102⟩,
  ⟨-42714320024008353430665935419470404683025391609165888,17260978869288103292914858317649232⟩,
  ⟨-81493160871137108111683948771768689763551899220773058,12800915775528776694120046448107650⟩,
  ⟨41975688320826258239312615186164121591621005349054860,15979765286663891578631422377872972⟩,
  ⟨72712075600209790563308999416247425708878190958288994,11421586126644236692704077186206494⟩,
  ⟨-40889326333003064714808708201425684872590458932872550,14911867042683191414606461959394308⟩,
  ⟨-65792502247436870980810132344887813644858977405036202,10334662086091881746905295879535394⟩,
  ⟨39679848823652236344741722633111153139588500141738564,14006002794642518689936495889259522⟩,
  ⟨60183742727593535698953914650884317605566589314175962,9453640200927299833162272160846988⟩,
  ⟨-38450327256818110206729192392987887914359882581858778,13226129002860737167480686602579586⟩,
  ⟨-55535538621520479542478370252535664465803968477411026,8723502007326048570344504949988680⟩,
  ⟨37249048598609380471490422719272905503794756493508036,12546276379675983335365957369410646⟩,
  ⟨51613833083072282305065925089666872189479223455585748,8107481941869485526697201041086286⟩,
  ⟨-36098035592190904206489510799174439492692964817790938,11947277409952215222770887577781530⟩,
  ⟨-48255913411911898303374818805674915224235908595098574,7580021153356379692569200233291598⟩,
  ⟨35006207772473645545331116769117036275110750055103762,11414671288403084385892694449583322⟩,
  ⟨45344942631519895383268358721178561554528122512349384,7122766932431676506662976833789234⟩,
  ⟨-33975815457900459697832081905868849143174293568136786,10937333196688215111163505474072252⟩,
  ⟨-42794728029983808963166573687339240856058831322271586,6722180159568516959612201771572656⟩,
  ⟨33005722700117822459369071540326916283828973021370464,10506555628807539833500129401387524⟩,
  ⟨40540211291594995281828505424690321208070695988106286,6368041498432641017235083494835448⟩,
  ⟨-32093133976118783387569332418668737773167121291542474,10115418077656807864936287950359832⟩,
  ⟨-38531311657786430069758116865245075201015606597688432,6052484281864030302235929891318382⟩,
  ⟨31234519394902181162142075762713892524762855748736758,9758345023540778809724660520430274⟩,
  ⟨36728814415297025998898496697914363001937803068740566,5769348677108001704947020291643782⟩,
  ⟨-30426113387205525804105953011292505613625348583373944,9430789715518691930725922994558824⟩,
  ⟨-35101550648844645996657740441173974482704539783943936,5513738682401019002124102340515416⟩,
  ⟨29664180735385055897032969604424195212046270337961112,9129003799397336066449411116259516⟩,
  ⟨33624416875961494654799183608111557529775378000128888,5281711051938064882374622417895608⟩,
  ⟨-28945153500309716274069252230386969623025979123990924,8849866696956039463713983671287216⟩,
  ⟨-32276955431740851343276879482424643676300541456512246,5070052303230111582992695657254740⟩,
  ⟨28265695655006661768605893969064277137959220622023104,8590757331987796157667661878347592⟩,
  ⟨31042317985711840429775623830741888214305820246601608,4876115906715531306560647897732604⟩,
  ⟨-27622727252872605421948723108201735354056857785630204,8349456369218808201416558910860554⟩,
  ⟨-29906496271425146317798265604482540164343576026073298,4697701449045989140294896884410368⟩,
  ⟨27013426244846691610317983543997597656769198509868502,8124070775043617233561241194519454⟩,
  ⟨28857742647711392621420341923785770725266673916711564,4532963615061748991098217697166158⟩,
  ⟨-26435218361417638429547220710278184898411413135361288,7912974936509736548092727414168428⟩], [
  ⟨40664800700000000000000000000000000000000000000000000,48⟩,
  ⟨-77329016071642776780529905920000000000000000000000000,6073406720000000000000000000000136⟩,
  ⟨31707804617321726667250812030698192677906127280000000,4980650302361923090640378640000232⟩,
  ⟨25776338690547592260176635306666666666666666666666662,2024468906666666666666666666667018⟩,
  ⟨-21138536411547817778167208020465461785270751519999996,3320433534907948727093585760000492⟩,
  ⟨-15465803214328555356105981184000000000000000000000000,1214681344000000000000000000000638⟩,
  ⟨16206211248853326963261526149023520702040909498666664,2545665710096094024105082416000802⟩,
  ⟨11047002295948968111504272274285714285714285714285712,867629531428571428571428571429542⟩,
  ⟨-13287080030115771174847959327149718836455900955428570,2087129650513567771315968192001154⟩,
  ⟨-8592112896849197420058878435555555555555555555555558,674822968888888888888888888890226⟩,
  ⟨11334281904477544199150607729068623795340412481676186,1780384838241119174622560745601534⟩,
  ⟨7029910551967525161866355083636363636363636363636358,552127883636363636363636363638096⟩,
  ⟨-9925656202478585721523246017113219718509527481396826,1559118430388234510528503328001946⟩,
  ⟨-5948385851664828983117685070769230769230769230769236,467185132307692307692307692309848⟩,
  ⟨8856142729787378164242461553467355282655486492625846,1391119646952134229800699321145232⟩,
  ⟨5155267738109518452035327061333333333333333333333328,404893781333333333333333333335932⟩,
  ⟨-8013356593708303615939243959539754144639435075047618,1258735110269466810164281728002830⟩,
  ⟨-4548765651273104516501759171764705882352941176470592,357259218823529411764705882356002⟩,
  ⟨7330224191906215806764627389072580106855354885532518,1151428923522937315509690808160170⟩,
  ⟨4069948214296988251606837153684210526315789473684208,319652985263157894736842105266688⟩,
  ⟨-6764084954912024366442116292432154689211430593189804,1062499980130443179172618457029174⟩,
  ⟨-3682334098649656037168090758095238095238095238095242,289209843809523809523809523813556⟩,
  ⟨6286431364280722266753659019227059209577084640042666,987470329566038920852338764572818⟩,
  ⟨3362131133549685946979561126956521739130434782608692,264061161739130434782608695656716⟩,
  ⟨-5877445433986755290420023709765015118481552685546376,923226969864383224877833645207126⟩,
  ⟨-3093160642865711071221196236800000000000000000000000,242936268800000000000000000005068⟩,
  ⟨5522896722502610196286947461416008394530375178288936,867534588497467355550739914469014⟩,
  ⟨2864037632283065806686292811851851851851851851851850,224940989629629629629629629635228⟩,
  ⟨-5212287180464915094084575055523061214703883108093720,818744155727441706055423514865006⟩,
  ⟨-2666517795573888854501031238620689655172413793103450,209427817931034482758620689661320⟩,
  ⟨4937692873301327022679513297869105852523408434864458,775610982822306335055499599254260⟩,
  ⟨2494484389407831509049351803870967741935483870967740,195916345806451612903225806458324⟩,
  ⟨-4693014094158142726236339708749662125204215825588682,737176930070028969539209057043756⟩,
  ⟨-2343303517322508387288785027878787878787878787878792,184042627878787878787878787886068⟩,
  ⟨4473474592393620474367269479947450614591322786436386,702691745774219641724318646630428⟩,
  ⟨2209400459189793622300854454857142857142857142857140,173525906285714285714285714293590⟩,
  ⟨-4275278074748453823675835162856240171999592357475660,671559109584162872883507894263068⟩,
  ⟨-2089973407341696669744051511351351351351351351351354,164146127567567567567567567576024⟩,
  ⟨4095367001991169236465657226874756966187246994820442,643298744360475670598942583527638⟩,
  ⟨1982795283888276327705895023589743589743589743589738,155728377435897435897435897444948⟩,
  ⟨-3931249683452279654985003611724221929003405321079440,617519256248044096159560042352290⟩,
  ⟨-1886073562722994555622680632195121951219512195121956,148131871219512195121951219521854⟩,
  ⟨3780874036060616775557437600051753977306270023885156,593898304791821233381509423193724⟩,
  ⟨1798349210968436669314648974883720930232558139534882,141242016744186046511627906987008⟩,
  ⟨-3642533889196679360460483049553310818377873106604998,572167885337607290522350304212404⟩,
  ⟨-1718422579369839484011775687111111111111111111111114,134964593777777777777777777788680⟩,
  ⟨3514798410552690138669689885109638553499517394027938,552103243272070667350499690639060⟩,
  ⟨1645298214290271846394253317446808510638297872340424,129221419574468085106382978734946⟩])
private theorem b0OK : drive (row bv) b0Ks ([],[]) = b0T := by decide +kernel
private def b1Ks : List ℤ := [187749583, -185653370, -284908167, -187739416]
private def b1T : RowPair := ([
  ⟨-55409332000000000000000000000000000000000000000000000,4176⟩,
  ⟨-1983342250078224304752553907660000000000000000000000000,896468245580000000000000000000029976⟩,
  ⟨17018667966454721058139433763418500561498364684644000000,6238160107334824273408642685804106090⟩,
  ⟨-49230788594025892222010536080396176999036755739880982912,18243627098817715081843882009035108692⟩,
  ⟨60578734725472485245797105763005208649288765929944280520,30108693440597437511557172210354616334⟩,
  ⟨-5700957077112100274547964937556444851590302724783063370,34352903766542353173459122736361622462⟩,
  ⟨-65587716698914150039230963445542991223909831196312136806,40185115942462917166327369219026418240⟩,
  ⟨42316000139571762234279138665487756783516714028136670802,46824303842305926027984488732105053226⟩,
  ⟨55131245651324198083173193964902122434346481021300896380,47262577115173171523680467096445350760⟩,
  ⟨-65636652236685430037420173904239560999019195762460162468,55327859344428631036509399955971040150⟩,
  ⟨-41253465684668209400432026650184138389363920807702939930,53038268375640972569680673153096372174⟩,
  ⟨80770037911065397423156103782271389691901332945140638524,61257533260544586074002528805208449666⟩,
  ⟨27306649287921029669764141297268716809585431137277978758,58452251989682931129710676125010026722⟩,
  ⟨-90746675545602312344750229600442669606170906709158697186,65501861131553268096928961108777571040⟩,
  ⟨-14293400147931477527152471888864098488690279827981195700,63019329538701605604199142843171663876⟩,
  ⟨97352961030940462545001037825741139684035730677541507892,68609209036076541104476266368842382504⟩,
  ⟨2464662840442402536516470566976351239022012524111549042,66856098471683722273627353626534852382⟩,
  ⟨-101681741997487412986584341812172050031818551409509296480,70971026949192978198344520565520269756⟩,
  ⟨8186910288453685068374195261528876739862779340195714848,70185119018004290266671397201164931744⟩,
  ⟨104428537954635864956520326328139580896527966280070042918,72824758331680605378117495749983502866⟩,
  ⟨-17755015602476571822423810711211448862016797847580032488,73058581213728948074525453489716380606⟩,
  ⟨-106051853957317599547237852211218028613437997103329827670,74295822525805529697880142903845920294⟩,
  ⟨26355701664225170273689445517960806816605666799290304440,75541385222230173251020359838358421276⟩,
  ⟨106863194532366696369930210108059629966084769778926946836,75470784147879568467068198659148998738⟩,
  ⟨-34103242694012350929315983643287089174424939849465837106,77692667912331830860708267963336894670⟩,
  ⟨-107079676531082903770095397309367308822912718579764604832,76412460518175513865018406145792802668⟩,
  ⟨41101641176977913796255905131647512584994356845083166536,79562745935468174236733787207892378460⟩,
  ⟨106855953232263216828633650056367721640791774845300485730,77167670394827295010517842180591422562⟩,
  ⟨-47442422565344764004105855169934311685662910045728410848,81193536266343052695871346395928620142⟩,
  ⟨-106304243029956178100981662245673631593035352088683196988,77772011690234997072455689386903610226⟩,
  ⟨53204926342066172877018754066478276442123411494196506220,82619767584316605041506369759883962898⟩,
  ⟨105507271024008858058556839236858914791352657031920777092,78253002606135153870842017038545630182⟩,
  ⟨-58457500971220832894952799006794143809167352087498583416,83870237794350552412401207645256071430⟩,
  ⟨-104526851268904692351770833604903370694766264583194229138,78632221506295282049784040000392912466⟩,
  ⟨63258930377648123974796594223965102922197849962826457162,84968914504503505877182312890312903700⟩,
  ⟨103409710147576825626969980743781647168483174983344483086,78926802602284307003820055074207374246⟩,
  ⟨-67659816687949788720790581058435135791094572352981524812,85935843328966218795121111740555019922⟩,
  ⟨-102191518911425284915407552374119823487014397795320923954,79150503513252233599162762818892070588⟩,
  ⟨71703818055027030249231758950336367288048648612621534714,86787880429215076354159020679671605084⟩,
  ⟨100899737132837313530604523163978290702238154727881763958,79314481118434222576800871820603508486⟩,
  ⟨-75428716244485453606073921203020425146226583817788003528,87539278311915106379630963657930769242⟩,
  ⟨-99555650432277221135566432344899106230252569138930679544,79427864469094629577673929313568898866⟩,
  ⟨78867320361335751756322236833276586724519780212435858966,88202153559738124592826423590371026394⟩,
  ⟨98175852184579011733953616732503638472014886717849282196,79498183926828559991707010061751856576⟩,
  ⟨-82048224834949289381308554064382921677618496142208552270,88786861040921349507722154960962653762⟩,
  ⟨-96773335141076807536820088427145655710988147378763719212,79531696782889727214037836625032628138⟩,
  ⟨84996442628297699738062960214748825307209939036248609014,89302294456226402960734924999386821716⟩,
  ⟨95358305259374479059666459014141142544763486634572917784,79533637245790578981289984603515090810⟩], [
  ⟨-24924154900000000000000000000000000000000000000000000,1728⟩,
  ⟨-1530528720108164993666496863380000000000000000000000000,369573965620000000000000000000010858⟩,
  ⟨8258145237331287392186438365606850529093197063452000000,2152540574384404802000246517356033960⟩,
  ⟨-16124600209227460970449868082570446015124908734118755326,4971860703742181107935314064018813478⟩,
  ⟨10532063146861786850315915519432681543215920562700588748,6350291828039108159889467379074013558⟩,
  ⟨8888353637238973066442232988216670676249859445590265540,6255453168245606387245208153185673070⟩,
  ⟨-15829198451746347392496867379373021786830121677352368396,7830876454129185852282333646486437858⟩,
  ⟨-2906615945958979589891816968452441509642292988423674408,7517465601254320134527292031795369546⟩,
  ⟨17394508413879059077898575250767699585916128463800463676,8476149288202584155006023997748979672⟩,
  ⟨-1478191461142440760893593065176920946049609861839710664,8378205069082296856411803214843701196⟩,
  ⟨-17596126569692498375868308979731478958167743166297996052,8771660357632047882273442189004162328⟩,
  ⟨4726869886637201028744311339298279838468546088384672350,8961616480932024839724988785014683350⟩,
  ⟨17233579871541109834150167283754345903732098786976097094,8895613488340367762752258096499780464⟩,
  ⟨-7190302318430688680802824759024688416728272265966030414,9361690559527554242927293535356009310⟩,
  ⟨-16629378898952046319696975872001835095124780849788878508,8927206848560423929237247455355858588⟩,
  ⟨9099511054252315161599599079932204953594592256315555350,9640670474743807152256845429535829890⟩,
  ⟨15928292563619665674234592254196711418435973945924200954,8909631443098357548317954277784577516⟩,
  ⟨-10606776173875389627395705993043346236998095705139849484,9853182376060043286547739196586283968⟩,
  ⟨-15199591660235628441724282647019391749485670556139749230,8887065492813062668234694769872727948⟩,
  ⟨11815010553332043990960292976657767819143721076122610142,10005761939004994262419159342116110556⟩,
  ⟨14477459984516588159143655740396581109223324800925670092,8856669476507207324383241328179791138⟩,
  ⟨-12795741255087113602932970607836526606039374142508121412,10112263905423379809507483891735447068⟩,
  ⟨-13778712027793564570469693544081564446589666320639289838,8819468818612529931174062745440579314⟩,
  ⟨13600006118597803113108380589998013428494325755617986010,10183598604957288048643455720155476128⟩,
  ⟨13111182168682737272068305460845003836529649539762400894,8776984654093708894077406300158648704⟩,
  ⟨-14265089829407378873474063604166204907749393262388734946,10227927509519704827937235415204559298⟩,
  ⟨-12477935461011396878135786476938117235698981176693944280,8730586586372988121914403008402434520⟩,
  ⟨14818801112062834011740946698224184377311468092581934438,10251347336383951268440011706600384364⟩,
  ⟨11879477197356659294444617535304198926638795316291472386,8681383789796158998206240229582166420⟩,
  ⟨-15282263389994086555027019829588257215955348953133909624,10258451878641709235838283046652229826⟩,
  ⟨-11314951592855263090003382232654553823892843166922317454,8630243139068568908929822069937105128⟩,
  ⟨15671782615292535958327266033320091903297155576949989522,10252740417974352530702752584368184656⟩,
  ⟨10782807557166429978237049007411271421796308797162239990,8577833116015442393390055924396379896⟩,
  ⟨-16000126947901756629778595534481606751465064524809121458,10236907902565374093774559375747292780⟩,
  ⟨-10281173728888328306890246088738219331789062256294945158,8524666633006074323567022718832956214⟩,
  ⟨16277422200962142670713774687313232610856975628002000142,10213051381318782849722119068737996782⟩,
  ⟨9808070524585487486522527070085781163695149298357860376,8471136517756370107114893079581948498⟩,
  ⟨-16511790486764275361157682962652892181750380270607532210,10182818179147932620192630091733498194⟩,
  ⟨-9361528896803100814596856414145698480883375782559619974,8417543327478485781063938949453592928⟩,
  ⟨16709813625503005836568993566258631208784881424881690948,10147513476100739654821921758100249898⟩,
  ⟨8939654900333197892205448845820267458187045630986997490,8364116691244865944211713419042332136⟩,
  ⟨-16876874686464400728155420923056752927243931929059337758,10108179353612370627797460044969898716⟩,
  ⟨-8540662513497141965261301122754495132455651436080805550,8311031569454518248592227458195137890⟩,
  ⟨17017413301248600135205363977255645368915165419117648500,10065653561999083247375662176040037802⟩,
  ⟨8162887843277272182576261525255675784631711535250461244,8258420633555747675285547580054932464⟩,
  ⟨-17135118997106240667698755619833701401070124528872635648,10020613703607519832899749812364756910⟩,
  ⟨-7804792504536297478673083464308929134823876156719519364,8206383716626411970636384708791217710⟩,
  ⟨17233079333005409227695604329520716188171632529064718254,9973610802589642795428621250078224932⟩])
private theorem b1OK : drive (row bv) b1Ks b0T = b1T := by decide +kernel
private def b2Ks : List ℤ := [-1096151716, 527498999, 1036718266, 738247222]
private def b2T : RowPair := ([
  ⟨424848956400000000000000000000000000000000000000000000,141960⟩,
  ⟨-4677560841889709576668785927840000000000000000000000000,30698436098160000000000000000001529542⟩,
  ⟨111065874788558843549266772768337292629036901298940000000,329571570822495463722516012113988029114⟩,
  ⟨-1042668009266309546194708881201070475574623309849633415180,1663630789476482250829501778921230028994⟩,
  ⟨4569428236661427628414020815896002323326813800304774952144,5209756103425140544174059358896317260512⟩,
  ⟨-10799708902295974922586860813541029926860237857567139821604,11364012586120177219210744788289151719034⟩,
  ⟨12792022900513975894039302113161010448373722290764729259740,18685494493582836816689372372034176007222⟩,
  ⟨-880776992591625124098734135248807256047341674870129985660,25567257390314970445655831401930685008926⟩,
  ⟨-17831916205004459817292678642354506998434463442275880976434,33930696636518547903120184689342052842642⟩,
  ⟨16123753602226172761977600245394837500340236316528843659668,43327676957946257681861569617426905058132⟩,
  ⟨13244233389011217561946832501064322339742895550188494091728,50973305632651664294407895346612153708848⟩,
  ⟨-28840041148647345907757203271623757401344296378164450799718,62031881657560430184470078759158997417736⟩,
  ⟨-3070931445926604031684162419962136794743149781105772592388,70204357006139254032852650720938065928364⟩,
  ⟨37630555826500628320064483875954915975715778471621827467988,80952983097760568860002931815493038242000⟩,
  ⟨-9966853067264470290204193634852999597482205400424086089024,90163196760727539860406287524226594219252⟩,
  ⟨-42569445421185820224364756097505522901037149851786069046736,99673711170805935315356812342535500475350⟩,
  ⟨24214987068698677953823505038114044613907287197599412740492,110545468233602706034144453198991158155388⟩,
  ⟨44151985352622036106555015208307978481147814710420111254968,118434186332569030042308961451332896120796⟩,
  ⟨-38694253014545706285465519438245240082768253212717081775122,130738949874612723728853652518094400851170⟩,
  ⟨-42942427639924616488784014722184395470209188679354834645430,137009986617473231826705713584095690549026⟩,
  ⟨52834397745552656348592741950961783313501189679481924882390,150617884587250969351064997841152120443236⟩,
  ⟨39459861191855546337209798093485454879314246349282665367418,155376787401738051716964483566336117877900⟩,
  ⟨-66312192908028909934331319493432008265218098315097127392536,170092865031490639295490538701398229608690⟩,
  ⟨-34148125089052823290509146678380715460872628370857513493062,174128468303153426556654846075885098673220⟩,
  ⟨78954480179753096977860738434056119614214979795822081487032,189089842808093466281449213184445070458402⟩,
  ⟨27375247413279604619354439835757196381001113226491267567096,192944678419055757157424713485669187119494⟩,
  ⟨-90679745660086018022286488433219166607512868846852269390806,207565015840176196686538958308847521361920⟩,
  ⟨-19442316915883951944605669110875273194120605687740360485652,211578346827283827436053810585126686447580⟩,
  ⟨101462461194260686643826210296105031500625271832233246337106,225497090155892654867646513659403830185150⟩,
  ⟨10594325851925917036775609625593758567420483585436996985612,229933025299002286697330594406425880033740⟩,
  ⟨-111311032273246594673773581843782441005190150825105112862736,242880056943610805478994878866347736283328⟩,
  ⟨-1030336939301448095055799625641257220648940834476103645366,247954521339759179527809859803301842044578⟩,
  ⟨120254005960535411044727576791358511779516543083989057876090,259718009904534478946668714326462387172844⟩,
  ⟨-9087810469337314289928273111101750099183105148649694396050,265610686439187662776567200230883864434602⟩,
  ⟨-128331374289445593370878695176168909953835354542030301219868,276091223108173737085027427786573724993944⟩,
  ⟨19628334425014590373880721356008812435760622289083415977918,283024937980090736864524489599678351610058⟩,
  ⟨135589068073819879097732948400241640455986853920743435992906,292058145062433288234520608906914767411944⟩,
  ⟨-30483719973762871107733876785035900069356629810172916367820,300140288677492266618048203285710591537882⟩,
  ⟨-142075474417846329893404501693021436899307853089054607213112,307623821001947612951058092167884249211324⟩,
  ⟨41566078421362590787490113763686887054974439645920812847534,316926168534629734310641600903688583224070⟩,
  ⟨147839251676254216184433315603436416924828652464315643876702,322792392275739750984004918947030567546438⟩,
  ⟨-52803438171540992444909641249833647350958961760587691166156,333367369962191546709586683362061953623518⟩,
  ⟨-152927983034898059488676532579290421699733888183973590212318,337570756024141999035205407274756542130140⟩,
  ⟨64136779197590093187128812382788459763018858682884660728232,349457102943836365103850342650253231669526⟩,
  ⟨157387374983975609766593277107919139402297248729549984567140,351967934595201044323229603148174129720574⟩,
  ⟨-75517657153731059324698846071105001507325014075923461134108,365193819974069775389194625564495864400544⟩,
  ⟨-161260810489854881482744026338553785501762003606189220163352,365994332736116546192022172076408092798880⟩,
  ⟨86906294035685196372663359679611751771773276009351481839160,380579442067646301759476225277804867092388⟩], [
  ⟨334702856400000000000000000000000000000000000000000000,58800⟩,
  ⟨-3200641728172606325986048423500000000000000000000000000,12692714338780000000000000000000580616⟩,
  ⟨76700307481872916701366359717255793043880270355280000000,124880399070307599493086144332146796046⟩,
  ⟨-564183244349452437342259162126256526943106423925344500678,570136771979977329093022316645160354140⟩,
  ⟨1930849572546985891105826505074844201536435592770521774034,1587304156259169061290241338127250806178⟩,
  ⟨-3416357372953373783576075886154739932813929501040889613500,3035596379941538828514181236849565139952⟩,
  ⟨2327033558010296772008855450005324710452955417615384402164,4392515975871398683675478200639477895712⟩,
  ⟨2270496743291236594448588502007340616839516087231357404510,5584110145082589403765658636843969569400⟩,
  ⟨-5156015632426501079434809176456448108714995125001558436146,7327722335348448782583466524132955763218⟩,
  ⟨549464165452642346950212524386975292955754063851503419258,8598386897587636983730723713584430691870⟩,
  ⟨6325288808875637805393724461205010479561583565234335091090,10114537223207116616368788167465485971040⟩,
  ⟨-3688290539714562614748926971600370648982865943072665842322,11697240522009697626886633502533817342292⟩,
  ⟨-6285927998063718148707224637737024638720698894559224904018,12846427337611206711562007744740657465508⟩,
  ⟨6650860691960985256972859403326538838272320116936647152602,14693835111431267659113582359335345436796⟩,
  ⟨5435045035099696402290657557702436084941649744412417582012,15486092171528710826085409689004096033122⟩,
  ⟨-9270618462737334069485566237713563129306944830931328733840,17522812098592542133894948254470865716696⟩,
  ⟨-4053989419026280507996930999203696349036889530766319023012,18191752392433639771976315692231787026880⟩,
  ⟨11510395031556537184383495475583819186303227338013922569572,20168155812196039966915677988118069848240⟩,
  ⟨2333781943561199615376376713194146891518943465311475757672,20830570755596542891127810794516040802700⟩,
  ⟨-13384019425241624651519919082895056215349182611004389074058,22654598141582579563506637047499397938244⟩,
  ⟨-403438096086247368176117826387600009829168147113535106592,23407632728797282789049624372214032250612⟩,
  ⟨14923945219014124764883055098928028399462289882405225192308,25007736133238580298704198240203600130262⟩,
  ⟨-1649495313468616624469945638371305832906695232658963373342,25907625185034188529648932622547822981980⟩,
  ⟨-16167538790880875498979701777376890739942999504495538839906,27238226717027803648576592040019603793974⟩,
  ⟨3765235648061492699454184013587325318997354765312111818726,28317219339119589303020999464357254764196⟩,
  ⟨17151326618224927627199829150652473226773444824242379332646,29353114573337517084485260910609044364848⟩,
  ⟨-5902767683798977647027738488749438755233005628809009694892,30631801626137704147595750306092242373830⟩,
  ⟨-17908751870299586264236606202422953030337535959937819455210,31359627257060971159893271633654151092042⟩,
  ⟨8033913004695389221287215022569638678503621223244412892356,32851032156463924592598666601194686081166⟩,
  ⟨18469498190467164347910182089537813950590702930900697743184,33264994390801682080927366201495132159170⟩,
  ⟨-10139376538162725766875568959334654240200405905632706523828,34976866448220561148553164900362089357212⟩,
  ⟨-18859502412678308073862284848902145519212268690473620422684,35076203810961967542664842729001035332224⟩,
  ⟨12206075569969494066837190501854208711276660081060921651672,37012506180171243719947321729773168254098⟩,
  ⟨19101250382668006447077302829670144010752181086053820301608,36799859057171929842694472870327713724472⟩,
  ⟨-14225310558049888919337023825272266682475830631387280611752,38989653870164461339099280509912859051886⟩,
  ⟨-19214167408480350232266796236448513394853871434992657770098,38477581060805880048679981023710879603940⟩,
  ⟨16191496196092603706777075211714792476941207475944152547976,40893797038855590443039913312005328495472⟩,
  ⟨19215017416972803559844051827037797887626671565062504625250,40103136223033416407025839118447990185686⟩,
  ⟨-18101270659569514844528409768472808574292090507707968447898,42724373675629980861166347052789951130964⟩,
  ⟨-19118273966594926103228908549262268020176537004481844488850,41674859549160749336316205452470650098446⟩,
  ⟨19952863651454091187375814205383692337894743601881998115900,44483608360859571636681604640590322372926⟩,
  ⟨18936449759904365184991355398037668444155746167418220701466,43193386983896517598784786952778701205304⟩,
  ⟨-21745643845037859775555208785748393905006634944187121803088,46174459128949977270382088259007400117304⟩,
  ⟨-18680382329569992331544291444703448906829205118367899591088,44660277586506143041464506030966783401230⟩,
  ⟨23479792173270776119407349980311480768985600524009005052544,47800103819845403650709668441091135688020⟩,
  ⟨18359478473527036943273617669455088532345912972126468122694,46077485985667288785798603857584791313822⟩,
  ⟨-25156064367915890006835022242772309889572871440664820738450,49363739045938948781627389923201504171218⟩,
  ⟨-17981921910394822061599392706492662616462100679368498500854,47447120412741426481433275116256032170762⟩])
private theorem b2OK : drive (row bv) b2Ks b1T = b2T := by decide +kernel
private def b3Ks : List ℤ := [6890859521, -622203938, -3805983158, -3168404415]
private def b3T : RowPair := ([
  ⟨-1059078192500000000000000000000000000000000000000000000,4822560⟩,
  ⟨-11596017587567469789437909467600000000000000000000000000,1044164396457920000000000000000069326734⟩,
  ⟨435286956740294109626530447648246212808793831030148000000,14976941234867237680624571290803041617288⟩,
  ⟨-7217457674801879735865882267883316119913461438596429742910,102967245606234706221738998000540064933900⟩,
  ⟨66510510298450127416657863770102204000301448586766970473650,452695456669661903657955150488176327355994⟩,
  ⟨-355899611248548913581560815189716848404419215637639661533108,1434435659756331551602116358108044955991210⟩,
  ⟨1176345762911729791616041200575110893797014183067802661637428,3503854619538388310978379675682219800025326⟩,
  ⟨-2405219026355471419148285613336967927092535477513952143004764,6916851960203246157409197498124329429957622⟩,
  ⟨2608689522952774534137529898760852585148928223870082336753042,11544396797738470563200132305214926041177584⟩,
  ⟨150828569827844421544794364135208521742687723756470179508794,17239657552630080143245391308072134261378216⟩,
  ⟨-4575957260425498954301945774913730702123515665249825239848440,24603706721304592926803740086702052166157848⟩,
  ⟨4589346363866128944104892559004265897701013282491132557402864,33479461508306295510363959072455890319141498⟩,
  ⟨2975249876960989597794393129207368789886187095305573245098206,43205854483140597881163579733784896742663030⟩,
  ⟨-9118186446212111118348000888317700099754629597916966343695054,55144279152954547091874394986081513224645996⟩,
  ⟨1735210664856169847936901238017167283778228896098512310704494,67685362824248322435372226515546595247830206⟩,
  ⟨11851470687006492778002069786436322204537805431374937112273180,81888695217713573989708080792651563909621706⟩,
  ⟨-8503065600974807129653064291485050205761357181827620050086120,97663803092764768452619850563828059885667828⟩,
  ⟨-12077850640270364887250126179416345098646617794343244034630158,113663924801737629228403191403373457945286932⟩,
  ⟨16277858471410003395482371817693482460660028648746248867978342,132557052635935118257200177485979901612344694⟩,
  ⟨9618207499861145654600380529459821299214225585771494032326938,150364616314465424278386381297845456921038170⟩,
  ⟨-24189831591087677158851333518682323750992661356234968847679264,171898018960086727172563265794489894839158552⟩,
  ⟨-4586063369869041835805513664759558082451653337697203294986380,191905670579015792726839752985024590023386830⟩,
  ⟨31576236001038511332939237577863847166969576947421649700367000,215312915559499987984528422342465707086028522⟩,
  ⟨-2758922705602800638622418133533503621431786856835437898220836,237766189246676758736602041039658564649995678⟩,
  ⟨-37957793941835091106248112168281058258229064355417675783718992,262489315322761898337866480187147666450712972⟩,
  ⟨12095779158372610641160601647384971779844503559372070024103154,287571133538992119292717069299902047829339198⟩,
  ⟨43003464238386398783971830695012890315230529211163082580395232,313126938440547845133077589288863914385411240⟩,
  ⟨-23089587337071726191992331819580078197289789466093772994193214,341132711982280259587749509376936129985766792⟩,
  ⟨-46496806474908788240101884297689247263885387331605888780876712,367140507049485771998612025849991908762904548⟩,
  ⟨35416818721683329288235091694466955216054448250540065047519822,398088411324311229827583914691466116542645886⟩,
  ⟨48307797112820534611289942045055881544702032478879206723187488,424298776593024150674966683207944461022541770⟩,
  ⟨-48777925537099082583031084612536022259762949498397396636653032,458030363371811952267671987456147920466916460⟩,
  ⟨-48370496723855756062394661871123357381504258472309725041948162,484270555094751696303267354424158823186355096⟩,
  ⟨62902658975726456649078589966457928428918396702723449268634958,520631075267095795754056227443637928358474050⟩,
  ⟨46665837816801815753293222784314770325128365729008858483056614,546816945332035523547451096608606772494933378⟩,
  ⟨-77551322073799442467857454271866321295228941173486855525662590,585743148715488610163287065114624735206918610⟩,
  ⟨-43208555662071610409197885509289716308649946762134214687793934,612250590044158174723036255483053466325773568⟩,
  ⟨92513830105895768418695690489202003357867868477405280291061206,653185507463037335864195988517417632537753228⟩,
  ⟨38037349609741511609688431640352092206557864310298210842168128,680555086095308725827468222328499897723700760⟩,
  ⟨-107607667356419623598215639088913085273405228008673573178385924,722762132061487741769170103677492182156967878⟩,
  ⟨-31207516501739225713772144735518648757186957317982140705473030,751280547579453020566911043103289013907140872⟩,
  ⟨122675367450350227239249270002218445759954499625491578714247304,794283621298445793505048063296079034118684250⟩,
  ⟨22785457547818595862993883251523672516792023717701244426256050,824184850493120648038907241421025532586710968⟩,
  ⟨-137581871934395539580475504791443074966117888699551762995546918,867572308835676971697079986615924556442375066⟩,
  ⟨-12844598137852261128466830669918941162425078484885396429636322,899068081654262852350248815745000965589650220⟩,
  ⟨152211960906561835939636204494683580719266085521293934015408572,942463536615480112258927739979758991753161786⟩,
  ⟨1462370950179535348750763546870870873731379876033877523252714,975752842620347192800329307957675395639972726⟩,
  ⟨-166467854804946677081160327504825898904924172559308357659672158,1018805603551551087850893953190391605118498594⟩], [
  ⟨-1078651093500000000000000000000000000000000000000000000,1997568⟩,
  ⟨-12321256830980055780698854107380000000000000000000000000,432430743282660000000000000000026917628⟩,
  ⟨312978988135639321218644107925590236170870285359620000000,5813567191923630138192753553529596677762⟩,
  ⟨-4692309809278167209355370984938118164407924127278482945820,37344808299273223737629089327164675186286⟩,
  ⟨37153872609066698627538540005825228449784649749256558822378,152791385257805768137268453171629745878966⟩,
  ⟨-167588588677693994755100104775315527201708619694448698065486,448233296382580125519650352820046261092332⟩,
  ⟨457343726205655859317863539477688195943229394545380721401792,1008346454069510383614123427205801436472038⟩,
  ⟨-727693368580303399429556008362621815893813785796734853307232,1829501546182507824194885165304830102193734⟩,
  ⟨449348958046267993795864140444134353999723259442113870277306,2830926432556976367460422735752293863829944⟩,
  ⟨606132377129148094518131766719460811765505495032081988457118,4025309320417759759222622892365141007895870⟩,
  ⟨-1388112029879444593604852805307294626529335581806408267035472,5581475680050989692591072351854494045563602⟩,
  ⟨347437914042009040898636658450442989864467210414895575170724,7227277739451446469133461231887463788272902⟩,
  ⟨1779616490800799876074382634851071717595100758802119654850388,9126543845446424711876288049845279608789648⟩,
  ⟨-1683277348027966607687272782104984599043486780266676178412416,11301095604370832613731208705295251726147958⟩,
  ⟨-1502942473175212015488438404670389385800147393824880747684888,13441151844001465941823693115274434331981982⟩,
  ⟨3054438779699127996311256742843844200595036836627402406148252,16087284317550696858766187168140042657813218⟩,
  ⟨619980117752098819974755464627733760776171603972707254436298,18552564428746480901601036133863099522802370⟩,
  ⟨-4241367364015543698074724989848559453495480809130263938092976,21487139407010888859508913381144443368832034⟩,
  ⟨749810034206584458788980044282655966405369279581327252369378,24323668236967952789568556131314732008888644⟩,
  ⟨5119484658551422988318112690255916873136833960787907585248372,27409527714366691572942198021046855467511466⟩,
  ⟨-2480472081057163313387174817179478593191548022392920780029086,30671266847872352111848809434544793210150928⟩,
  ⟨-5626987855838838236627654829650107275912646289086432736906602,33815342487648202350091634576608399688346182⟩,
  ⟨4458452294361774882527829552618033393357899773123689045843990,37508160662917206973694151733041976499538428⟩,
  ⟨5741544835561556783157140786729861744650759738747290651846298,40662789770286610754102122285588859086954916⟩,
  ⟨-6588019648379247240141187782890934217513345905974466641662150,44769106455590468755988461357784904848879508⟩,
  ⟨-5464825176378953212112017673740213365678660193912485339880552,47907988355284452595571792926929448879856796⟩,
  ⟨8791269511788180448202757348623014682698802436721538304917306,52395312451762159278843030505285041903422218⟩,
  ⟨4812556312397795556593815763073352413030936030484511283046086,55589957202652380345482166744236657864023386⟩,
  ⟨-11006163284903385509310414896473875361910500076500585184931012,60330376576633510693514713760793876027396664⟩,
  ⟨-3808223740174742332248340026766690718262878043025000876190004,63657993746571791947058245700155182394682632⟩,
  ⟨13184061920028442030580666520607110923870472433985858325264920,68524788476259701759141747872411441946870580⟩,
  ⟨2479118982082652842344762644026135731434502450353512033883864,72031554847549155452078878651162945300678146⟩,
  ⟨-15287341042337698664416672726868441174334094424863349582231562,76935743770713578698858326204080446013579694⟩,
  ⟨-853888635662303853743072865474658858917179289588022398281502,80661380413190228853668792396961370827631258⟩,
  ⟨17287295884177039595355738914440968084413909330309138205880528,85545528565195166695223760581580014162682214⟩,
  ⟨-1038958517851601869044729422020192109838031415039070056525688,89549119961355490495660990947731547090473006⟩,
  ⟨-19162381972671207121521124282809034358031648105841133689819500,94345514199857580602273387653650009939625252⟩,
  ⟨3171933148649117483778448998105768283899734458408827183840712,98662813187467859015039308567074813570253802⟩,
  ⟨20896772133765641115381346966888208206159419848893859129539928,103314073475448719027520662102673995248044792⟩,
  ⟨-5519057592354538250248887544640396169508452002082390649279838,107970451936139935576587650836019181453702594⟩,
  ⟨-22479187982701587709651921096304395055436342582296656385778050,112428313360847835695141512196620479803366122⟩,
  ⟨8056111073025601382970623335155940841776151888540649909289220,117444398713248195825163572472608895497275040⟩,
  ⟨23901960212550826476319955174473174214265378554716554989561234,121667122578835059060396116735223948329816080⟩,
  ⟨-10760719747985695536879657634104152743692409133039274235316434,127060357712694078426376593092662878015021084⟩,
  ⟨-25160275551943186152543392022002629761324285746312638661703576,131011496263798474526594827451572526062400372⟩,
  ⟨13612350940744136241897971548879164407336505935908861479988154,136796840224662285281979307400833554291758004⟩,
  ⟨26251574246161796865636048812158972866817648100349842274048010,140444461337279070639323341370668245846678476⟩,
  ⟨-16592249998022801988472848120899298898102928160267308677878876,146634784017640294828196389013922720235843254⟩])
private theorem b3OK : drive (row bv) b3Ks b2T = b3T := by decide +kernel
private def b4Ks : List ℤ := [-44805320969, -8702521822, 12425354877, 14477568414]
private def b4T : RowPair := ([
  ⟨2316810778900000000000000000000000000000000000000000000,163825176⟩,
  ⟨-29531384529432367843769341509200000000000000000000000000,35475125248561080000000000000002945046096⟩,
  ⟨1163473334544894250706567111131321785068474358191364000000,636554608936681160422674519036967304455638⟩,
  ⟨-32511661469387007759768285238670396513334374476389317750984,5521416290632034217331520540654024525892580⟩,
  ⟨480345628561037080762937007650864390144237226152274569447300,30911605073456650184396109583069988694599996⟩,
  ⟨-4398115509104464871575752077395174453571923594744560960368144,126005097107210398930010226364581712975790996⟩,
  ⟨26301052541358273538611980657547515021724787754779458992656222,400327178635091702268727547958359495597682010⟩,
  ⟨-106403626080315748124113500263988822016055543724340014202040730,1036939505944214780145054277995054259551746010⟩,
  ⟨294133172396968705571993618157633066561274709011896715790549664,2264662058351893100903759149474604754270047680⟩,
  ⟨-533434245269559424155139027785992453412548701215848234164569336,4293393082635197378013650807990076233418880068⟩,
  ⟨513254067277746359547105925887102581461301596290674653451241134,7280263311087553906700344468355452186383683154⟩,
  ⟨147200760935675059729566648305667713001729229580252748507952134,11413533068765155986395394219545532343128825758⟩,
  ⟨-1152840880181857523877756771587306135454720302204503829444484556,17046011709322773513504157297327482081909982348⟩,
  ⟨1156710594071540321928649315941280259991023639267322077134685808,24297238895529284721002591374586548565060356806⟩,
  ⟨717169733201862245580967767643684654758102357040832677858855070,33223101867412165567826248675049339329822583188⟩,
  ⟨-2547223081023895210487536630372881505373731088306368015062770346,44337884216268008188843638060930369642408307638⟩,
  ⟨949861358195377707603340993007938091967056095594336287053561392,57433168068319369946022567267321736298240141706⟩,
  ⟨3218814427994638581050770180373137097393789665737994539598295280,72837973156233968393057676046783332607792929972⟩,
  ⟨-3521735877207323366588125412042306753184160118012091534037347416,90879451233510643427172915134889329531003439916⟩,
  ⟨-2636386883011641607017198808495181834290589645815689192098552726,111041313884102660577872096733234092866910331390⟩,
  ⟨6459496864614706601588970974610212757988677878727067772287687722,134528563203058230714896295716286115466062760966⟩,
  ⟨554611789942824780294112436233064758825370447486454642886825812,160161311042927938874102760606457416587035107468⟩,
  ⟨-9183980209010980579138613386649728642053795385464885752148958312,189206642866705541367291758012441241179682216094⟩,
  ⟨3037546973438282102289964062609588881802271019634266996039267784,220896396557323777879092428881395929518113009498⟩,
  ⟨11167194489954593512531803711399493506711724203860368448052141488,255601869429810961235843852765232225109037434744⟩,
  ⟨-7985172841286683736991516302221832565663217056853042739569693820,293926076904959365293801516435400815892271229232⟩,
  ⟨-11972569767012235259805925457448737881342737853627557334195661900,334415221068669286060293620512585240308579137144⟩,
  ⟨14027213718197454369728530558551746846895730102990710390046337534,379707967466340110052168133218012088607979827450⟩,
  ⟨11266299223111694793648850945333452673500648809249888901317165810,426141644205816829209642673973978863289802726888⟩,
  ⟨-20842696389834502126385399456781644463843988420528917063055449318,478609321160677944078667900266609426970653577040⟩,
  ⟨-8813687786430947500503949556865554726641710785990870519385757966,531579096476654001477520038133857452140758541606⟩,
  ⟨28084113626661975483002285429844335200332595069920396474375040846,590942973361930604620901643181646506482548887616⟩,
  ⟨4468578071668876245385211058648681308118673924804335665709906700,650884290925681674711226330250484020891386131768⟩,
  ⟨-35400422124486367444959104653651048114492975101611638211421640856,716957063560214356053367198938497375838691058350⟩,
  ⟨1839695887553020252743931786464358453078925584556945589849511442,784264553409199426753642596062033533698769562520⟩,
  ⟨42452193568675929230335944179022244645392505619815117455356361384,856777386142050313240179531016019976016535415322⟩,
  ⟨-10119497882874217544825082582018184037282427570633056753674702534,931773321890796737030618150920311483091598668644⟩,
  ⟨-48921070054770086419342968575484062825221332177643283669704947442,1010508871689371706802054218608541549793623766918⟩,
  ⟨20329095181334918753993132988619881719128930252841354697208559966,1093518186660612337141586808572366836145152587996⟩,
  ⟨54515195832963606553562480400073703753445724879668147702263387854,1178261238925313622596619309204595205113643607240⟩,
  ⟨-32387416707616040267766106432015828030084360482878224397147461520,1269777981406418230430905944625100039417420051142⟩,
  ⟨-58971869495123073741987188610540532411059254989553862090982456518,1360333009712094298416782212105465277761619537700⟩,
  ⟨46183252368044652915256541400199028378983076410601648372499424444,1460512701520932836834970259325047046404614474998⟩,
  ⟨62058319045391816380723789516550790009714238795206200840528353024,1556749129023641699873268928148356090848251924462⟩,
  ⟨-61582959381685080069312451913414649659440085779522168493066497400,1665603840792621711888036586774158270382763824042⟩,
  ⟨-63571243511922318816508551682154008980953880673827337811603799904,1767409981370156621102369754073663069422966392032⟩,
  ⟨78436821527967053496632662512689810771470362960726021921561362708,1884934259423922782787957998362065284807870635000⟩,
  ⟨63335574327552614555970645107904699310138270508599498005360800630,1992200766376707185558201595280719067200855463426⟩], [
  ⟨4957729827900000000000000000000000000000000000000000000,67858608⟩,
  ⟨-11348965692308822944558132564320000000000000000000000000,14693972476076800000000000000001158783820⟩,
  ⟨947174457720573616931625492686014797656664610063504000000,250439422659730966047084482077907721110596⟩,
  ⟨-23042555847757647980065252939295708805219811809409955527606,2059767686781484906028466168401294913044762⟩,
  ⟨305633759923277236591487236393067461794181615338801327185912,10915040805932159235177176865792933861341460⟩,
  ⟨-2490773161052673933410722649390059359686875001163824381928206,42043167953628654913271523386622354215731792⟩,
  ⟨13099778730958422801798307939926567007737615505435771118675866,126008254716322072134794613586872253238500450⟩,
  ⟨-45982603081341845377645695038027118328369400055945346355740278,307423946201815686057246277846860008867968532⟩,
  ⟨107501888477746465308095805321144566579632918249616681841613416,631958948067283255797923755024396427116184244⟩,
  ⟨-153713387311511864864095069513881448957983519791775538921699686,1130020978504738259273477300374644955955799318⟩,
  ⟨76892469682614103633527858558568892913935935693223049685312252,1820940305675273395429266463362583208349470722⟩,
  ⟨165537986859020362616921339346639511525297761628870016503488912,2749675321357574616543835166746757140324514792⟩,
  ⟨-348497566968944848676468294443573146399485476072460875932806888,3980498036776727774743746835734468948761442374⟩,
  ⟨104216532331664566330252872264876972797913958435172403348264780,5478877806750368744788767076874487440068276896⟩,
  ⟨466834083638087564687457724956266226816244988003580371798801190,7310619120413810198489361465738620495720757308⟩,
  ⟨-552022497039403655599394779519760134011806384465765323887417484,9515643027437661642640976125419968259992767928⟩,
  ⟨-306980701912925767733863153233219336978379418058219425306131922,12021007201696768923200539224246988577784781912⟩,
  ⟨1021716708060653308282499262358127758417430548535892368844160590,14995760984248122967444968765584456469287979662⟩,
  ⟨-154383146157116870489286207048423719238392956476644744426973838,18284251224947477776488821283428402971854050606⟩,
  ⟨-1370832974196814884632831313079781189310062988578135071295316336,22023749227328811949252874667289198060997871566⟩,
  ⟨876780378636435871333180247376151396231842978334143910930660724,26202533146171684152851065662962681575263153166⟩,
  ⟨1492359515134892508637372843682702575009761960530757584917891122,30710450422871762615024112639638969790714532478⟩,
  ⟨-1786862906039055340711597306100034975209350742486996670450363214,35828230180475939915351984514195870173109404012⟩,
  ⟨-1316875882843314465203840140960582421817532444157617073631936238,41129534898072810437221919945250700453395063202⟩,
  ⟨2798788105951593230317953209286859727846808347578964777106764952,47196588130069782402513806499960406251569808098⟩,
  ⟨807445337969765227215831499530741667167622605870214624790841456,53375783604913341501325334117217218682590324490⟩,
  ⟨-3826323236366626526713182155513440243361997112462150200605897188,60337856683128093478776569625681702518491657596⟩,
  ⟨47309288313088988229258812231071988699263854018789086336818458,67463989714505039554455636359247401741138084890⟩,
  ⟨4789429224782853765546913986052312894937441203691574832605551910,75272453106117923633081030862778035097019331740⟩,
  ⟨-1239792895634721886813747475738211359769338506498739003747801198,83398705826614398545487660759290279696179589762⟩,
  ⟨-5617414046377628376542277865291131772327008303804433671788596752,92004602983242037286806023386355033179461003950⟩,
  ⟨2748980455351976005914938632804926822346195902749141902855279084,101191641277519601289769818324432894303152615882⟩,
  ⟨6250051516331780699995056205734028524235649033889684263313887798,110546216560641329144176898310704665669184668680⟩,
  ⟨-4544807079366182733099777043791753082374905698899649682162542610,120833459269036843673545897875879491659796630616⟩,
  ⟨-6637547261816195653387928406320376161101647423181453474331429448,130899125645761876766088240355472138594527533872⟩,
  ⟨6591523440020565352117538858431101908877393074756175222004706138,142282310337557085691483570926801990352319054298⟩,
  ⟨6739891855856752092000639728033644368809927045785759297921669404,153039806412077715504529551736144298186015898646⟩,
  ⟨-8850197691674064182162372716064149272450813929583745796123183208,165524587232219089381792068226957496482855831946⟩,
  ⟨-6525924063459946102768995777683504046598317593152173033941163726,176961754035487734160946658206490042065948456772⟩,
  ⟨11280543459286593799435057480487145064686898472530384581241270416,190547239025841347592284632831005878040393609232⟩,
  ⟨5972292521047232274763136322638897754215410298035149035720934972,202751881902222696865076754903434211670411115320⟩,
  ⟨-13842229095934528697562681247237698081820817664153904341100442656,217320801944429605616229783731060623337429205632⟩,
  ⟨-5062421864490812085627845082375434792542142907821452321943455050,230367139190231129802404693831576786112965349236⟩,
  ⟨16495794182148480777780976394692414462008094350923290210322437044,245810183415970631485064939370068380189183214448⟩,
  ⟨3785539618114552979139224645522410915263904356718545242121388806,259746509167465847156641105208845093417868011998⟩,
  ⟨-19203272129291366946904713247009473478932208157054375805330099124,275977064346029795038159370670951223759461039154⟩,
  ⟨-2135790567725517710572942924380588364099712356624499522721509518,290846559306331589494518469618244705802349294964⟩,
  ⟨21928594963218886575042600368858318274191536776464945947014172340,307781066202761686071897893297688148895945488622⟩])
private theorem b4OK : drive (row bv) b4Ks b3T = b4T := by decide +kernel
private def b5Ks : List ℤ := [283709618011, 128782815275, -15699059792, -64680370667]
private def b5T : RowPair := ([
  ⟨15298793234600000000000000000000000000000000000000000000,5565233520⟩,
  ⟨53896157225897488397982526078340000000000000000000000000,1205128697132971580000000000000120086755358⟩,
  ⟨3104457851781671419362591925523903107761186156930248000000,25964212928278324304807862225847790091131186⟩,
  ⟨-109273030058721408743036691651896345318857425883054973766536,271878112421292923103559644442769582119362744⟩,
  ⟨2373308282674843604902493454559437132314912117431281442493244,1847295515781398374663630699602631548197588638⟩,
  ⟨-32364211663824823626346645221855928228861087436043016210073916,9182153528706145577956491714831314470494409294⟩,
  ⟨296715526162740717711336596342835903375802916715319298176544836,35716009477915382315606057817910093941967215042⟩,
  ⟨-1907743298659951064432439931820784838163465932689980865350913388,113636581500835130010190708636816296463678087520⟩,
  ⟨8827866354053966251492848565416555631808832382682018211544391850,305415173076251930459957757981319894988519026218⟩,
  ⟨-29713519026228459729498621751945114803886182253143584925380412346,711196068576292481915075316536752736549605596636⟩,
  ⟨71818188931253709357021518040785237290146465429863476782068449282,1466264018024182551992327707483901557896621983798⟩,
  ⟨-116780558195763018540435120795547362690316541665794823499833644792,2731048806252379107254160411599947583659398633740⟩,
  ⟨96015005153142572942454418947487518407794192659043681850891454758,4688891686187990427556336601810966199551042072006⟩,
  ⟨63545821985551460658888125949657703177173219409149854810127219488,7566430401833593596851723922899254920432911340962⟩,
  ⟨-286360384015062556189370110646054184745498096872385499961280998114,11652626554854384828169421414275882481690055297674⟩,
  ⟨271537635939746454620763255353606067922632967331479261582501492554,17195768547462248328027016973887675514300699146560⟩,
  ⟨189431752754764409800445894142759082962255479626633552816632584214,24475088189023959677701219830687565070823753311598⟩,
  ⟨-673162410231808080348809571084958273822065869707002118675163806940,33891220962152555311323763521424771786589859807604⟩,
  ⟨320479774768696022441799159229153133883562955468881049340215499290,45683971883806507172623812804303263864975980136128⟩,
  ⟨829004414755662366870612665381082298665088933493382632288206923230,60228342897576272874269479315668224449176049409938⟩,
  ⟨-1154382939179134148030477711701885400368139669623585377623583446336,77970097352127375190165811245935163584831959151216⟩,
  ⟨-479413398350914858088183180313051961297455570958500124105801623522,99065223279632784989856428487011996382545275744500⟩,
  ⟨2073575048056799085021761011182423831668204406601710711005919329600,124176351897139716574053708813212831844434656512412⟩,
  ⟨-512908918143859389426398154039613276930363527106839965063022223974,153382517264462506770092494454921846842706247854246⟩,
  ⟨-2770040976408210481369804192164969618160437640805457803609053732358,187248371365847907093585477164283646821523905660608⟩,
  ⟨2148853899603481758492968466285154488829133911898294181999040743346,226195526514699786484460395273171146625710719665038⟩,
  ⟨2932034469932989580579768609588109115909732888119454265321088400714,270245519878410586540321211735815108468765234258468⟩,
  ⟨-4308496141863869362409421679171180817219616534513842496202396637872,320478957839565910429660663355005080697332134157878⟩,
  ⟨-2288363019780028528395173667473135430144884878691294159096192114350,376267509058777129689819056221678152186977568205494⟩,
  ⟨6778844904171194654011018503657222688926452720966788564313904726878,439228572337641581317340845209340683482744101097610⟩,
  ⟨633800360439285570493620321155851061388653659922393010011846589768,508425252833373769917065736710676673585831844480472⟩,
  ⟨-9283880560101690970148820255822476656340887427869503601810442386884,585429372539816464342165064813145088385476171963304⟩,
  ⟨2159643524162503449137375000811007512734124934827166464505300379720,669647800151991180533018568387072300903441755568772⟩,
  ⟨11512012368168455426314729600465890646615905375972361084143164452748,761982221326347110636545616285100168170003743229266⟩,
  ⟨-6141063749807996718652740614323685549683229627761769908119929871430,862882150576743833003603611259291186393938294090016⟩,
  ⟨-13139004055358714579768772919578219128614357797972130377879219838892,971818047167469427311141818959286263743138815584566⟩,
  ⟨11285017901204335573481833464625412321646096568253963942870817830492,1090911460003516673892006898696934161987207066288652⟩,
  ⟨13845961505668365267936484000609707509836378790696961815862289342178,1217726098010378064695247482758461064965759976887214⟩,
  ⟨-17499293936375711856382957475729628679155116603195117941686531947468,1356449216066212881209641606288004058803428599871924⟩,
  ⟨-13332723197739364743363323109128564123425734147425781732578428474224,1502400496843946576881839219273713060078089086750664⟩,
  ⟨24634307152061598249014041205666726250515023784992570258620147647342,1662078612757274752277478788452208729290878026897630⟩,
  ⟨11327297347368529254605791705388055127197089113484046010225299130374,1828850672002720353629073340471060647921910265348100⟩,
  ⟨-32492965243475879624900268876122142685735285601504380641411983531670,2010336209898832955606717987752555823574468346515620⟩,
  ⟨-7592062047583922347455990380940098881681166923834035157987372523830,2199424545458341558079599246703592204774923381570372⟩,
  ⟨40840282487767169426791759062939260399326793997119045222406279336644,2403735202266941706639831904269952004322252467721518⟩,
  ⟨1927405781700581054619638200935616677372271357476533243355615752042,2616664581269332574021955682151144625448036758130292⟩,
  ⟨-49412327357053913965210710555869457057610461779898960037605649553966,2844665477421936472444580109468495730578876495359104⟩,
  ⟨5826599502060736084549849578473941008727644720785134968215236923488,3082854156481981545983327760443520127577424982551748⟩], [
  ⟨-15271587999100000000000000000000000000000000000000000000,2305195200⟩,
  ⟨-22696104406574059771555134270920000000000000000000000000,499179893233516920000000000000047666157878⟩,
  ⟨2464830791141630289837119069650112851858192680913520000000,10305308535817020166101326105521477085305986⟩,
  ⟨-82032856008555958354145707027627808809032446057366651316948,103278152771517343952240145621813716277575822⟩,
  ⟨1637064798056432734645334479727175899270492766791420319845548,670851249089819669510765996956645830341509690⟩,
  ⟨-20366189778309996260909182228613936666500156653666555282586390,3184656197240417191163686857823879392162842558⟩,
  ⟨169550918694246735214166314506060537279283712312353112891857680,11821433510492551909175201910883746525762137140⟩,
  ⟨-983085602849711793254869735809992640972036306658855151759129256,35873492463764781593697795530040395648400824000⟩,
  ⟨4065769567695479627016322949250427414938429185372079934890986638,91933197864841353648492010879132401868663505096⟩,
  ⟨-12056032200246080877235737376643436803559766753096012739094096088,204164517543850118340555879009072461597703833814⟩,
  ⟨24925284764411018486893091222947574616771244411928419661050051570,401901729080873041958633161249279610663296537356⟩,
  ⟨-31874167482099170280549012164223097187591944910023082181756538160,716862845333857205840007244209692952629268642540⟩,
  ⟨10699326126860864771746785372677835409867654329674988742019946402,1184875617854092983381507347263991876995411660444⟩,
  ⟨44923221588420580722462273560816009838996444507847241329853781508,1853368023490289372420112758276567735097517351000⟩,
  ⟨-84275989013888052353299431223150996060500756895601740243995486302,2773677454268067735626692274923830596549461945436⟩,
  ⟨23785752110843632963835336547293605785145634970904822435731007050,3980806897031113283167552049797369856439578171618⟩,
  ⟨120677676863087298870059313391676054101578389200858138469101358784,5536872705540159995777877355186139804530273758860⟩,
  ⟨-157422778354315554345699319642267423659992627341556625048774111566,7499216742956033376288428490027688873807482998390⟩,
  ⟨-60559833503625472182275198927122292024979046254811609082359581430,9895964941538083504631867210915914911503562034246⟩,
  ⟨298334748055301317247386275459121348013091962823959504650306494508,12820252814233123808555084881336680163359999117826⟩,
  ⟨-117698774563085371624054275259170640210576107353297313659525189706,16289605242019764328055402730437163003903615260752⟩,
  ⟨-377699307248267547978359269382057712424665149676281435234983722334,20372877617384384905748834629303342469548678238736⟩,
  ⟨399337482351146443273286468737333345465727329686627603784895005812,25149387064734728950971601196309989590037324700158⟩,
  ⟨334928103754449964567732486170590962219363280377678174548604827946,30595889267725610362516379731013775586463863021140⟩,
  ⟨-742988683912581504521700071578864335696746342406898603547763639072,36894340829252673669629441689169130001108994553290⟩,
  ⟨-127299217731797194089631430870356301112152549362556696500383983192,43940007043459984362568072374345713349526025796714⟩,
  ⟨1091594010612499930673488202286363232122179759706174164677111933446,51937508910150611723605247862149185422540377592812⟩,
  ⟨-267014021511513510031131893991262361027202585855456953755507684922,60807946341090827187620249299732281087658678516092⟩,
  ⟨-1381648171016387171547913012776945059156662173057268420235836717778,70674926300060754487911873541915544105942258036104⟩,
  ⟨849711082836517420883647124454192787230545533499052973056670120328,81604818067631066185983863856135619745387287064520⟩,
  ⟨1550069683045558762443643634232931436777289943807363637667278699554,93512152778739264160716742828983009350633524556114⟩,
  ⟨-1605010560431895712148822316196718939634701109270500507880056192504,106705607053585968074873622362152809203141245910812⟩,
  ⟨-1538853423466375357351573738176607920934826802634332110103607685428,120822038598445021786097025458508176950544401395996⟩,
  ⟨2503007197642775051684466124777955091387535689159507970829451733024,136463304374991128902367366564387630965906460496300⟩,
  ⟨1297931379742405423576218043380192091676229320326279017632868441548,152997315066305120022130629102591953826660468973470⟩,
  ⟨-3503086474528271968709786450226104349388907638447335169072998562686,171213091607460240013931337082099728524136871635882⟩,
  ⟨-786694164024509476618059958258596788658870142892031191322453380580,190370335064136367835040189692141579679610666156200⟩,
  ⟨4557064876171275829092278212074717808455630043467193489265035158806,211275930726188211421415907877190116586700553909942⟩,
  ⟨-25436469381605882872385407615683152860918968552604691007511693358,233257429360712723153374743650797887177534026783558⟩,
  ⟨-5611913161539490729284291141751435474718378759476823930535286326160,256951337785867541282557011166690087429710392126010⟩,
  ⟨1159077046450818748175860443851751152156454836706139533740264572582,281943238257536145778455961055219389819220213103162⟩,
  ⟨6612025687295161285436593285219239478706748908968794190300880003068,308526584900428200427121349747811575467534801992770⟩,
  ⟨-2625364342420542831990345376875244569360280405110104282217082393232,336711615507582155719226279292320377540491833235956⟩,
  ⟨-7501054162016092876703328956344070789405715756677640450359362120602,366273169375741237121379825405437041575350430711930⟩,
  ⟨4426684416115628055808925146638810601910357579017313187159173853784,397855358888655899257280528091320324107733158425802⟩,
  ⟨8223350120190821389618013885024976685423716700392506178877177218284,430479812158803265628853028133477749869989122637418⟩,
  ⟨-6557532622932220464875462825403337995154282975330164130790014288906,465603506743892574767054136212724766847612473266680⟩,
  ⟨-8725069766030733518995518252069343540548184403150650713745814273978,501377933462097174861616692528756545723852017573518⟩])
private theorem b5OK : drive (row bv) b5Ks b4T = b5T := by decide +kernel
private def b6Ks : List ℤ := [-1348413499549, -1321520227944, -391429108873, 200853298927]
private def b6T : RowPair := ([
  ⟨-298652490465400000000000000000000000000000000000000000000,189054114600⟩,
  ⟨-584023679381690603516003031078700000000000000000000000000,40939033228571933980000000000004760248674204⟩,
  ⟨5545248269296552149534415283389951811564659373490844000000,1029451327362680889962262116910825827935631698⟩,
  ⟨-307643759144447222148064058201817422923382519942350697342784,12630790556833238838469813713552882931227328238⟩,
  ⟨9113533635572353691348342290322800438887673355529958104989204,100932121229513482110030672798798238381249812624⟩,
  ⟨-171567456410112920813561479177844286741648908175227180320599346,591924632287933716026223485582959272230109493698⟩,
  ⟨2206384092791875893154711197515384666803750352219207410036205060,2723302841837186684494539157769555353158433079466⟩,
  ⟨-20271762595579046228776478243355087530824623993115959645426695134,10265327390257246787670045207365443701102678537512⟩,
  ⟨137288341219675293818708873957646442677207924923753730379822655116,32707543298997592117075092101822586567727773744888⟩,
  ⟨-699427595426838655338661792418137092540199527703264650474244863482,90236286071676848005317503806070265417852445881994⟩,
  ⟨2707612343841034293760966463872001318630901685340015980141898081122,219848351674945889505334648893107356375165662072572⟩,
  ⟨-7938817883683854492863075244899517762536806745181693499336940271628,481097495688712368604053673011432841847951649139750⟩,
  ⟨17165421237796545192495916155274406049345480954596648682791318319326,960193254818380967174479218846765550608207408324614⟩,
  ⟨-25083906236947310883034434014565280508893910711737877096195918294978,1773092404152523826110302405039556645075705422388618⟩,
  ⟨16571014782772668849180082778224999500452074200530867595333204384474,3070564595577910250278915104176677576812751526186260⟩,
  ⟨21841203793837226615657536012710472803777426169061514416610830020836,5047216988271225087944051000630340771547971900431380⟩,
  ⟨-70017008220676561321799350620031672382874557550216499558078407780682,7947037641507072963912339237739741791895416723758984⟩,
  ⟨60291160122818099641024488458340780834023750010943488964454203407468,12040930466874783758888556362236327661666651367663538⟩,
  ⟨53058778769290789488547162971734870332876652075137948082612851218246,17654673576085286346949852679462553923162656975016236⟩,
  ⟨-172706778233246272417220965734164212424964022730862388671649530629538,25182770490421371559953433012952690088138132119307406⟩,
  ⟨89802050195522659638702312223224260804414671515618986906094599232906,35022994959440965703023070581796844977998115641974096⟩,
  ⟨211243699623831389940998249969719788542033162259294008489200038147810,47653293892482155121005066213061229521712927361834218⟩,
  ⟨-337936229670218679230063118762629902829135640152283376391204767717102,63620454966584218050137192699604311185287444286881494⟩,
  ⟨-73401843830364707458494499153636546374599520628462029962095240440410,83428796730038610937166555672734953745499441935560572⟩,
  ⟨598991448423390098987473648277259324640439938726926590921131583248528,107765668288823444798969346516006775571613070413348170⟩,
  ⟨-298145373022831652698181120022780485675533039034145970666446103507712,137230699458336347454076019210928150300841870588916160⟩,
  ⟨-736898923802243185749781327336508172148823755433403090653568863340316,172529664101540754865518569301462153781671911602890560⟩,
  ⟨894166996701353415625990503912248574175867955673870707337651520048940,214485094111746746175732517234067780188068056828721182⟩,
  ⟨605745790505438507386656231149994416379914367467624932218963739200534,263707332008060835092415965919426739962162749770290060⟩,
  ⟨-1636350321831742166821882075243954346516187318094522886581203817539452,321292531122049487340752375307692798752703542408632218⟩,
  ⟨-79673275268229054925926559865505078858550743982696540598946807357230,387794542382138158227551370211308027183613732238040008⟩,
  ⟨2387287014962951692829037123921203131764393961999044567740652678806858,464395683336300741660323023103164850392419614910873044⟩,
  ⟨-925188359245203087248926558387841763452862659361993343951809482364066,551842007742730528755051970955068624966299629854031010⟩,
  ⟨-2967109241331297510534616819173731134890791242915422746757143041172728,651142245736711005098195107927314138980137230591164846⟩,
  ⟨2437354353482782285587443543871304356771133645742306753107209846784496,763498799927179649354594217693170517625536442870153580⟩,
  ⟨3172442196087805194086878787388396760008512243993490640436864341068352,889459321915250262453371999661133278139595963624196212⟩,
  ⟨-4424168898176831512876024978905919565621367011136329060842273407236662,1030896466603915626469656596721173746150713728371624782⟩,
  ⟨-2794868292982746762681466853404778772204906347749329195988910639039858,1187792757172695892892543329647460691769786374128324088⟩,
  ⟨6791928000115829111845059002223111601073976866953421117032030678751874,1362637466880623875362912113439617878879808424294027706⟩,
  ⟨1637303227463319064149655530014240342870823490572234701303860928586842,1555065649478191170285765180152521850978909395671071126⟩,
  ⟨-9390284559918555610122712865524007075824612875937407182137964307242420,1767753055314295779078840777772689662586166222914038964⟩,
  ⟨472471017996255612355101941342209391284610412742693980121899125032014,2000504796156102794357547573900658072992005554723804330⟩,
  ⟨12019474882487381287978763958557919551466899651651640036224342357980422,2255666549541992032768488303539457934812661338506227080⟩,
  ⟨-3671325404601196154913126037706024280056594080293721712196647056255596,2533714269200911299842477046959686862593968210048148650⟩,
  ⟨-14439184560502054248781521786410465723824524103431411945680920598739078,2836120163566592344731108111633093306745010106221725370⟩,
  ⟨8053238642468945117958801342513518780529453331778477778531859270553156,3164689495105196813740470615123042683419425499368837552⟩,
  ⟨16378152150636845458042849338972311035232991411928433158836604085155428,3519279111846670490338403084969395813442375851450967650⟩,
  ⟨-13664395544420337285761560055660417333018353139833773790610471893679858,3903621060724651448084973178194893106529206703098570544⟩], [
  ⟨-43171917955200000000000000000000000000000000000000000000,78308778288⟩,
  ⟨-366373632779919576858407254613860000000000000000000000000,16957501005819142580000000000001901256890330⟩,
  ⟨4244213210219016453781710666999424141955555629265552000000,411145555864154728440659437515405484377930840⟩,
  ⟨-242733175499940802494635094126289474817421074058454460109330,4859670500790212145509827738937308516260419446⟩,
  ⟨6632971531482779494451604095563811130677273825531104090177926,37379584926533084678291319140001063873685178684⟩,
  ⟨-115873301181924173843376711921241125817607976014043804252884444,210858195418047397205134914703680977781921603686⟩,
  ⟨1377718899300658978180101693800877908700438722085557898890225576,932604955476456255442814442395142315554076183788⟩,
  ⟨-11659705060012492376170994238459909083230938639192784051471244524,3378281391604219844233868783314547704106708087738⟩,
  ⟨72398773098880787106231588673064433622155725935830800793697363384,10342714639132764709494473337549736763352831292718⟩,
  ⟨-336099250162993925749729572881036843416215526990681534133010256224,27421425692417203055250229728553669732505140196116⟩,
  ⟨1174763109198010776143763483161178917276558908265171470374147729106,64233648862888427468061538249323556163557702846144⟩,
  ⟨-3060625196559580853466706626682797197482808043535734236164848692948,135278008625731026343083492160673991396164184877518⟩,
  ⟨5683604685779858808294019911906997047726258522726129675589728069036,260283920804642740215740149551574290995906943586494⟩,
  ⟨-6424698666615399832409412524783484187473897443385150805966733353052,464576309432969304857755989911983248711178184768398⟩,
  ⟨720688240373344288830168943117880589525490847655668913029957345160,780346962414770000379313127930019159769238072619094⟩,
  ⟨11955793200658392240510915986151420097367195882395666841822065750932,1248763416234349299341779401858820463907355165365892⟩,
  ⟨-19815734200773478292951615802148131318416583130428001291439164204846,1917251921403293145040809386905785491700756890706338⟩,
  ⟨4275499292277173719264962779191396827256140636698553413555640945614,2837196651567228698671467024702201974766387384301826⟩,
  ⟨31180021340185127907026491709407198864265496917654102926566932222456,4073560619004674462356036166565004177501212064166972⟩,
  ⟨-41663308970231902705767032544155550894421193588105163709335601312226,5696043614726840402599882595243921798311121514660984⟩,
  ⟨-12758564818831533197053357256961986760124131687988207989837790514888,7774344608537132915320060931528551726357413558236220⟩,
  ⟨81618580828310788344943253794556144230367147187609106275244110373622,10401651722746131779736127309757816986323554296132380⟩,
  ⟨-46003320688426255506654160348772986489828100143750669874534245400640,13659288146742074240865541585172824095316601338027310⟩,
  ⟨-96547914389221311827851856120597048145615310640908956766424458919648,17642865423326030913678192605375914844559056710938592⟩,
  ⟨139475045190891291287263728148747257809512961091565481717568960456570,22468367430100388182606968361702569051363547622395798⟩,
  ⟨59544663681270777714955550613984219995393836686262386780504771927726,28216940957036205939547904522439100497253958429204842⟩,
  ⟨-247176087500830206145290538764355709078203249176611396729341094954136,35037956659209645557281407334692204181766281596092882⟩,
  ⟨48434782435592643952808823784123485836142699277208050196234683504886,43012724652138841338564277646158048728501800564584520⟩,
  ⟨338147565884171803034697775187767619490364620252829493398055138076094,52290671945346927423934137732025933136211393725841882⟩,
  ⟨-234526786354029023401730945897899449987819684693436358602613555029926,62999054861694287907312728443353109223807851331097184⟩,
  ⟨-376225723831559720567525789070949869583271097610783349201437808859456,75235857166448611103856733594119524638487009591309746⟩,
  ⟨492580125918877069250098520013050617851519832065056492786950618507568,89212294466945579787246601172247603021688865395116346⟩,
  ⟨324996007332556167344850496757736861855291781838313892497462108839398,104953179350519487178465311314328046779653975854532684⟩,
  ⟨-803679086069945271730000437253214576552116054092477430656268536162448,122754467215002657281988790768175419958774219778168036⟩,
  ⟨-151860210817867489997164678978884726755716671975348098404933396902664,142592897271266204996478767207937942372766774895954820⟩,
  ⟨1137853984043584825137869855399465440849454191559129346758828700998848,164785278198412257806304862718823025992271311950246660⟩,
  ⟨-168954523074611801819641214506170395010575570244183098960965473204418,189337586125932717830846369404231431100564308477098366⟩,
  ⟨-1456416310283190531092919781307193155535851090086494776464049473023274,216508318440052013751228742884104812371331378596327064⟩,
  ⟨654403848143124486377433575577665402967358652826561700065190865349782,246417852726317569622463029757273697339459756359230200⟩,
  ⟨1714518786310720853473622743506101378951445259084699917442419946649908,279172795162977846475987223953674943078139386890762950⟩,
  ⟨-1311513225073972098353631344192970969152872206309182397326026379186954,315098613091840859241601657996660548436609800809981456⟩,
  ⟨-1863678115828696484245271137546483483902870145808657504822522828422954,354066193669016639800496763402930054954519105476328354⟩,
  ⟨2136973915963216255691316778222380231165584148075220522915356012259744,396674788149860981203896102563796932404866194903486800⟩,
  ⟨1854102312081304380944689703483822686726428403940267725856881681300720,442499262270758777550489452815473304629516658905545500⟩,
  ⟨-3117280892927623818874656954238364352135417992550376586380537680599162,492459885033965641931269667042930284751983376860475914⟩,
  ⟨-1636738284976785967033018162617575915632645867534142132440355809434450,545848251606947924801408253023025740032190719512562826⟩,
  ⟨4229264328775158020377928002648726809317204108333792605584347880185330,603791901747821876393369943377146255093232474869072776⟩,
  ⟨1165005071429580146463590218648093573550304434049452408097604392463386,665460763766824104156931154106201278790530360219616222⟩])
private theorem b6OK : drive (row bv) b6Ks b5T = b6T := by decide +kernel
private def b7Ks : List ℤ := [-18925211664751, 9829739542600, 7879530184060, 1659949088061]
private def b7T : RowPair := ([
  ⟨1780690651981100000000000000000000000000000000000000000000,6422274662976⟩,
  ⟨-2099913091047035071251377321483860000000000000000000000000,1390723603088329194660000000000184836640949080⟩,
  ⟨3742288051459499861414740753020817912788454904789028000000,39979404881870619549906678946648283005108906510⟩,
  ⟨-770686616047721618982421166565957593711192607460524761113530,562439094985050937770075142284459935950497769692⟩,
  ⟨29182816422333245702374896454304881834554194443908302588629980,5167711363926042778338541664268596759561696516292⟩,
  ⟨-722656307382026703019672024890549771745392228839004278763362628,34931287158026258230207785796084795199498374298148⟩,
  ⟨12324430056915743941200547843827910312312190303555210400527000536,185592509839441975752669153163658486098349048057708⟩,
  ⟨-151848498982210536621509710683297464054804660706153982989910293736,808940030266843809174055154796378915607476915440850⟩,
  ⟨1397734740969303804640917190979863127703513818819926918872013795928,2982005601754629694313056006824392065264134175242044⟩,
  ⟨-9844597044664931937029916696038182892678373979070871831785398601910,9515247472054240306127492510222890121815352914051300⟩,
  ⟨53929233888993702810367257342934004901836586342895836568609014039414,26776582569776811846908326765893057296743880698547958⟩,
  ⟨-231889053262273863172354796831622210556723745124718105611841227757150,67501433393277245664092055611790366492615751013110350⟩,
  ⟨783174364003990610412062850396123100400808303870879502553740342893298,154528808121528674871676501632053731127523401942883362⟩,
  ⟨-2052503559275713121361706958964241609328590633481008368087020866326028,325198867525208459459080105768955308887075721612426620⟩,
  ⟨4019395155169769047864226451930076617444120690001892586525914597088994,636194306047586393419070784304881194737913687140176392⟩,
  ⟨-5254366181001868510176358313393209189057530935029690531920442940316104,1168980902511990985231817326976193961922279297813286768⟩,
  ⟨2454184742531092157949118750519809908590653877629215226335049149500772,2036357049907361265251059231858486388883822289821314484⟩,
  ⟨6695186931238071834836225594619975339540415113006681215570964707236134,3390255237411087951233285166796582211492920690355293256⟩,
  ⟨-16814304308549534091105991966929701474720120228448641703601335176803726,5427916966826221833199480404590256471086666907574076130⟩,
  ⟨12657917432833100448721066207466506812676828607901615913494910556657200,8393638703181921616011332268167372049681523466145798928⟩,
  ⟨15165430221383040600593672529532666802325038693939506272776316416139732,12592402880668103356525555534292734077762782582850394846⟩,
  ⟨-43443617120386640212362244328851462045220854466978047781594422111998560,18397749715975329726280268175072502431891799520263881868⟩,
  ⟨22543167824005827394874193278650340223040487725182212220311014073569230,26241960727504113072506853212646818582161777583143767710⟩,
  ⟨54198101171785151056133748747542097681053565042943254411062567508702382,36642920665922210249081236940991429925842937881237498548⟩,
  ⟨-92801976430445731576611435059238112240114385503172919117141378326105770,50205076720706394009544275834995507103443262925110237714⟩,
  ⟨-9029107172434657696992377085232621769847189930789519675592690129801340,67596232959858192694622915622854797193176143729173465816⟩,
  ⟨163684420335770740395889427195400633713905602616359808528363737271658488,89612402769477652005429472504757875968792110518043125288⟩,
  ⟨-112900402822639241702514285233669700106015683245551535454315877666244206,117115407645691276415728725917424600997108076565321185446⟩,
  ⟨-182788645212977553298644434610473541469275926234460969231853686285155672,151069637924599024351332543901515132304052786579111223590⟩,
  ⟨304063384161354278940991222256607004770399405521456485846758171854745422,192591886363414532909613417810753930633777702796239779726⟩,
  ⟨92042229686565709947808177502461519859464071921300310566090647123171772,242808094229707003119440317071522297712671616509001630668⟩,
  ⟨-523894932313486293824477048307689095560598871866952264710615406593772276,303089323949609407858946283723902418190075284218036725452⟩,
  ⟨156125979166295085925923895706607174567353532955145784143931100543081044,374781724879611633652200198360897165387130014901231345282⟩,
  ⟨701925285107409157042666275982506099594464908073929424246428746791790636,459453385032605134297310898892663069190053266116607455996⟩,
  ⟨-584935927387820295591165605118989345351367037676314151950467132411784136,558775133634015828532632301834373701630371791829363493866⟩,
  ⟨-746510718576335160836794922099597047749423283940481498387992619394554888,674415261628967085369165390631224212248764123199015297380⟩,
  ⟨1183619294217265760181656328799529966885747480596008967675679374230438392,808462742481441690882565571484393623794618165927793946440⟩,
  ⟨556728865718481817194856975005647762736380131319798461502191440454722480,962664716028475249861856481612609394482260947096765486108⟩,
  ⟨-1902548558749282649485970097024711865144324664378421416641538592337823456,1139492051151261696166848347818136701688338485427632434604⟩,
  ⟨-35338862508196816611331952475759997443260567126859564615756983999274310,1340878344145152642967855958001486812847120239237033546224⟩,
  ⟨2652846882060848390738959433937367346481930585540663232595667747658277554,1569517191786575172425954586297546271273353189434361207974⟩,
  ⟨-898767106262766757146066140110972267192431336419269526363457164953150434,1827726702481373959242900799464587817326116136727927584192⟩,
  ⟨-3309751760246168070301312825918846802261535869048870412762335094986710360,2118223738719793759039066821780884156832258067058243275942⟩,
  ⟨2299666461646366393900323559462182893211609068995124268568145248327024026,2443950520180565448110989982457802860482875588083938725294⟩,
  ⟨3718835743110484702459921045572848578367866707688164658203536156299054126,2807390096935905615531960312523428242567958041260019869508⟩,
  ⟨-4185661582243894681455832785166449796897074352111485037868647802767699204,3212322726323380764600472924869503551238029515356917435298⟩,
  ⟨-3704185046495855837369208192261990764971627967446417983809565922383642298,3660828193977296606566654512948196799993733272868622025930⟩,
  ⟨6532943469840312743243253040758896602367525906700670374981568343065428084,4157670176700566768081637167344838193297647436284673175010⟩], [
  ⟨1991770509494300000000000000000000000000000000000000000000,2660193266688⟩,
  ⟨2231087713606809084874850928808940000000000000000000000000,576056419745551160340000000000074166828102462⟩,
  ⟨10325124738776868945942484737993406068631697808162028000000,16041378587985105910920693320028681746426145724⟩,
  ⟨-616924367320873328899086428943443935228159537031757023283186,218459204746883905991142804393851195702028398874⟩,
  ⟨22117845853992453586193080490151173830821771346526375126420894,1941820168897257368441863473407978627708012560928⟩,
  ⟨-513606420702049599857851234732022340418592966778219675905684274,12691158643123339159287168483872987656357131004418⟩,
  ⟨8195759449061370872423490815205872993118790147070803563906492020,65167384278182466505051517234200601980781800451886⟩,
  ⟨-94272217470783845643439426087215581534840420643593136985851218664,274432836046969966113008206578792486725806043171886⟩,
  ⟨807877647586681734016419694303958830976749427465671755944746946114,977272596222596043853275477976970145075465607173632⟩,
  ⟨-5279417442904642927733409945443945892718704796433067484071752935858,3012552271605403147261938671775841418142528917507506⟩,
  ⟨26714461717841834812558565194759960490731843809580118372236810454906,8192028468846363171254386016358279171281428884882628⟩,
  ⟨-105436766623737067799475075073699844154183919619184330586855234171908,19966293783784866301132985194138139970925286393889594⟩,
  ⟨323615908312855817919767776016486203319108530122155910261504234981590,44228664325635683997523721279972270900040270753463752⟩,
  ⟨-757015726042242323065575517290708685535324592280188497789110023215964,90173574649148837796264086208872292984382433850464412⟩,
  ⟨1271426537427536689396493881981544009860209033734020583262123191712710,171186302997148384021836624425340965502782117767021264⟩,
  ⟨-1242659493083240770074003354949049523185079699616854543596105427504022,305863356338448320279338126101480749145454475763567332⟩,
  ⟨-253009717799068373967669161767041473707473690834912948280453865212714,519296411421992487825215654648296272183067937212975388⟩,
  ⟨3107312440648804125309798417491503365111451815886821614234924741923386,844496363616106857215945199606377742335849353766529372⟩,
  ⟨-4537806274123957844125870040777996916030870942504237846883485600903164,1322468840862622595407234119856082082420101578636061792⟩,
  ⟨478983336779066216935536236050572752134241629902864218697682374685476,2003201868859419037591766438666908785076039623800684664⟩,
  ⟨8053283267563254186868121485736654373008239386182448617859572291267408,2948658018787415190210016784418468763871920427053074634⟩,
  ⟨-10514737904752989129768577911486544327693014488719582943432072131272350,4231152531182514744818019030176970327264629977078131874⟩,
  ⟨-3087141283274020399393936097223048363681521870984474491395140360396784,5933671559599244197338661826141249039040868519871331542⟩,
  ⟨21603224323234561274482970588366275772521651236307759126336094169811624,8156213071277491363311202350087490547309344748432136118⟩,
  ⟨-14552849719152421656844386486182968547493236832498405741219035974220350,11007585041242012324615686932051716964638746993703060534⟩,
  ⟨-23986255704143694053638649967746068572526720823761522214609245445216552,14612117734633169917969046017731230447070543540720570328⟩,
  ⟨42873319903783971052372495349776323209124215139356092036921030256584122,19114548027254153349342860221669321917280642601072270250⟩,
  ⟨7388721994454174813650248526600404974707693389888093769540246468997022,24661308507469933328785639369747702618483259540157365170⟩,
  ⟨-73138646605240164546697001542915555423184377270419081090352983228824626,31431990083888016308989633140257505459467751145543156182⟩,
  ⟨35193712824660047976758978859027120670932107153228067462969478665939942,39605994806819791753961434472084216055378772209741580194⟩,
  ⟨91345317021978786096092027513082356838547715911216709201523544002909396,49386423491979812989269889162740450743362052049913431936⟩,
  ⟨-104758911650903372556691320044282880422790719709912123458129346753414056,61000978472131141239822154755363210197827519458852236998⟩,
  ⟨-80841270225652213184864704106202437882336062067919519628463912516120632,74664259978515019561320787661889063500034567177419178230⟩,
  ⟨194925888842282058528288697360465619326929484105383148481639335519253494,90661576583693922734298351754744780219215610769324701944⟩,
  ⟨25312414439683517955000414239251979690182497369923261285429093382131388,109222516295631687390373447334003969734454248648196776316⟩,
  ⟨-291836864251835444647461985839374355648592804919242675567460228786698470,130670912348677285245291560702442931728277841859141713338⟩,
  ⟨88409366056538941841749555152710402900253202726026043822484925217702766,155279274669944498813932349481301917539770555586726549816⟩,
  ⟨375063274271362342981575283471676977946171563368897898851097428625895362,183381649964645321766161840243933390899827026617270617612⟩,
  ⟨-268036514126999487145107284284209608452894825780561742410917604281442786,215327183542181118261708734964412694382606222848964918132⟩,
  ⟨-419198182632818191591900464668970933664483111687615132275528314401741230,251422218112229475999573440999755203763797136230256761236⟩,
  ⟨514158884851769097678411451894187261211275503617381573288169759156084138,292122893365303547880845200170653310288699094204573176706⟩,
  ⟨395840756092803024950600193462083707159050799964649960152133717440520076,337687262085098756674734326383073543739577365444809337370⟩,
  ⟨-819244595241517703852001305765470416571499098412671960858291423842505924,388688909691400339721768674502605753122504511440977272672⟩,
  ⟨-275731381790362015629242927962467241195404990617470822827534842295599572,445350162019278137473609263728977006878393909216782421126⟩,
  ⟨1167260800207141287039362400004769018735936142689971188535525716644109126,508313705225677301709927323848468534465387220489650391342⟩,
  ⟨30855815531127314614874041977841420573733682407908924944123481037469160,577831071692854629276501844060622917407216830023096659816⟩,
  ⟨-1533828037395167605650950929154724637689177539486361365165659607378449954,654545261973520996137997161863921495773249469133937337852⟩,
  ⟨363607850223509940324633348564547921351651589443431868394195061540469388,738805003139720531320563702615000632801086331875945757298⟩])
private theorem b7OK : drive (row bv) b7Ks b6T = b7T := by decide +kernel
private def b8Ks : List ℤ := [3635410559798733, -282833330806564, -167543412442011, -72288829778350]
private def b8T : RowPair := ([
  ⟨228732205396545500000000000000000000000000000000000000000000,218168284426680⟩,
  ⟨367369501271240702792201356991600900000000000000000000000000,47243699867111098481940000000007064686574127832⟩,
  ⟨-83735946650676690217038743634438070452429699086958044000000,1528259913521701069394898584832748979244129326960⟩,
  ⟨-1898070152621601235390444523102695504643836520323775142669986,24249531318300543450893783833013342057137404067644⟩,
  ⟨81575954995258540731034801899124831727465007714440050118960378,251848092268294500020057005077832087068943679097788⟩,
  ⟨-2562871492374346885911684776720033485509621015360221842694032366,1927984269604361781259019342285476537233105761031818⟩,
  ⟨55761623583698209398576313055803948752839052661689893340255423792,11619353804976926462236966390015011973584472923466450⟩,
  ⟨-882714062534804369982380352278316425079701011141510624839647752896,57512723133091977391936971095739910803792658944866990⟩,
  ⟨10527673540949860562982885354867796805485551507957969701029528473756,240906287393183497562525236136376246388974573143617900⟩,
  ⟨-97057005634505736135544521987522676383473241701962439220257126865596,873483198745141676537729876691362412009044010739302000⟩,
  ⟨704890315290202570182093350167633886039527590837183434335979442243096,2791169750400136485741468669888424003918025586645083638⟩,
  ⟨-4087271103336506928569813549726210093553276386691245254982273243579494,7978083916767603085404503289890852148555439426715300130⟩,
  ⟨19077441533358567413051437273314603224938744965501705273250157830459216,20659110334473650285908944944773413893609516247264236518⟩,
  ⟨-71847554032738811707939856302720412712638840927142612233681585575824048,49008929949440725766208505062197065778676923001948811304⟩,
  ⟨217120026827789752705098177424206166759809591737567796648439364328595272,107582432523397472291879929723131962217305800071599833268⟩,
  ⟨-516590954753737272122535376082716066399627472005198591701742822555582638,220530832690433164603537223635176931761746531905560923416⟩,
  ⟨921781125651691773359076114320474437256698694090240872192268062312691538,425674238130269809653893570148722465541040032580472157612⟩,
  ⟨-1064881059534518340244970004913905656407444342634768875851846101277644316,779560082472367599884205111850968567383007362175488092566⟩,
  ⟨236200222061307360557795787062988657216404858554393381502223020282472586,1363658918123420964969699758385702278822981027910223751520⟩,
  ⟨1910839284050675048909456443672948778371081844580612891218341042459245830,2291677847966608331884673044257697861436368045976324299768⟩,
  ⟨-3957412842076125709967769850854933540078157175153702735039420887141895042,3717112914071079847692068971289088230046938843851838416350⟩,
  ⟨2479859177310887845055246958711045147663577734830137021733391477659730086,5841360610819225698611750918407631415125462892286157684048⟩,
  ⟨4315484107174160009280807620729000956871349131173411320123185019418534768,8924974885796366838013242688436856070695216258972425317318⟩,
  ⟨-10749658440865301870362907532376000522924497828182770308368566650869625164,13298019113378782701598270657376489595090859747595541364534⟩,
  ⟨5192399130417990358997371168792454483310828695800405101514303013137185040,19367424229205718086029260377655566316551691754685861987844⟩,
  ⟨14059980362563500101179335045989101507880579740818485711317210719031595154,27634166322257784594327261647642596887014336329486459238668⟩,
  ⟨-24474450528720073160903187861277785254371907416197249829303435621283691728,38703554808941392438420264399910024374207922912999698038010⟩,
  ⟨-783336214738299269007230651828757536923019834538280948836564415141533340,53291172921473589341504902175980339025770214125191713737050⟩,
  ⟨43442897142067758021234908998723692062255832760068919551423764827079460674,72251055762042759587277423764573682551662593353950192164222⟩,
  ⟨-36142694186497840536429683920002723716533994779959655598305106413731523576,96572195441461020310663695782855722840111713343358927670454⟩,
  ⟨-43811509729705141268129212950609527653382769454665853091577368705901141908,127397593604873367278755208990319143036416823055677639677220⟩,
  ⟨92940567493343701096660005426689319077348263758522148986055811594564844954,166057735111724240196502200527235090514481230059369655131268⟩,
  ⟨4869873507015138376996521267641265521357212614444587399543859138565847412,214033718860072551151726392853047642559201153311689495487998⟩,
  ⟨-152021867804223417390635736697565717064003809524071622318426935868531030200,273041900966586535947979001577598532969864106764491289379206⟩,
  ⟨88976957379683113286682187900606253480693857597256928169574227889935423970,344980683518006744908231053011054106131483591228612370579854⟩,
  ⟨182944051360515283343190120943389967233009952977714418905136946368403232188,431979753086870976895121956792664412272027714886151512480710⟩,
  ⟨-241011901548814003924885475801002713028948638126152765665605568379457518798,536438044009861233631248163993576416214356195680887134790680⟩,
  ⟨-146800710033691191344505421335777644964573765128145051927056492467676813032,660932799359870053606579434526587246332095681368806625418364⟩,
  ⟨436868308398904436004148735040629389878790501084398801194223634371399360430,808426836301912606522179752741050447454884350350177973076946⟩,
  ⟨2977217050959530177338428161022962961560635390654333026972719020022212606,982012963576622929425672003339266943628115138385714171536350⟩,
  ⟨-641876755818554746804736804597765573524554208051315363841793474406717870688,1185225390551329576960389044559503696644433402381543383468976⟩,
  ⟨282954750923215954420618040262460284886827601090501347492208214642906081438,1421791484693782733982495445665493151646184813366711396144158⟩,
  ⟨801327690101497216470877246567363758948927233334989520724434698402000124942,1695799367890169289389587054675174940916361582220266297800924⟩,
  ⟨-731331417999578471182410481530438398779602552897295270554051670927841422096,2011737534510981934295798924127603126039298765180495695866972⟩,
  ⟨-843451688585892768361208029539201465922450041962287763998780263354255824608,2374216409759074404963917917782723947272162382954094082858228⟩,
  ⟨1341380468001606338962313128626494100601264269251346125008103633141066565060,2788601665913253008984066328107522847265807612168030369144510⟩,
  ⟨684653348449006339697360661419751356980235989721285314236050801624972830802,3260053374571147094321701997791310843003477217359172786997898⟩,
  ⟨-2085727259046893156688276606519239576641149883791529579043274091263842806778,3794822325597615204838814153204746693341067917910509806125722⟩], [
  ⟨-82331213423122100000000000000000000000000000000000000000000,90368262289200⟩,
  ⟨76147554217291036995425140153994800000000000000000000000000,19568975350902484048840000000002844928971917132⟩,
  ⟨69683383840149561128205845722154734806081346152858552000000,615407708154131338360450934727084805697869449718⟩,
  ⟨-1378086374631576243324466355991239731058488433057522651294528,9488100208206848264865821242581360606056279640234⟩,
  ⟨63800759102757674715878447055059383491625846660504456519620944,95699157966379660637760205524527399743316090426392⟩,
  ⟨-1893587960653173017345574810682891763022015405777301263571448922,711170993248537362790067378948819737709044749298722⟩,
  ⟨38881394811665924299421554167947773613686870740318844067498445424,4159051763249914597903755718974075165449095469033230⟩,
  ⟨-580013156399705900444518630671212318243468105559231365890834563598,19971022943727420865892395716609870498769690011043388⟩,
  ⟨6507083725022992849774503186472649414663499508816786560338423872886,81140982708955699068009454609608403095543778228449362⟩,
  ⟨-56310727134732149487555730427245003868997617356884621212077086494730,285358874806980723960293877132715025357303130935446108⟩,
  ⟨382877425958188324760702017945533307593314482912080784976434265271204,884548839739074819856560697581053378597584694459143200⟩,
  ⟨-2071507259204551531727339415346911240293266734568607111594418433245966,2453355372359349674355079722255180292334490927895252686⟩,
  ⟨8980358991372754404769248072305289057612826152006570011569729496144266,6167513605825964214237481935594776951613940694534356166⟩,
  ⟨-31200665938141346067009850568809424218552722278302378098112766262880922,14213899862187061810993055908124338468954017369602871700⟩,
  ⟨86030822498052977296903634270204096390406169031034469658682349141642264,30340508547455190136368005767212922968947006716748740414⟩,
  ⟨-182988081330238737937474311299749644880318804116999268772051131091898922,60548405958935094091424082262517195097773597604402661258⟩,
  ⟨278206586843495913835310934915652473274503217464292395680241502522585062,113937808270553572352767409404717323074602784193369302414⟩,
  ⟨-225765509924544749038149139550013022885295966144849683042834176397392082,203738594691040575361261003022054928432023227338077502810⟩,
  ⟨-156237042311150776115006613954863078144558888280968266948621884784790604,348546228331835088326951814369934396532209438469648110268⟩,
  ⟨788065853869528423638563390654117605445771179864013217459254762237646440,573693227686467293399620921130508102202260086838359607006⟩,
  ⟨-1010186362623808924508444559707696950497653468796983336329279854268607598,912436450620238591930574983377705400097072805017968058146⟩,
  ⟨-51656094590493850962559749388132913619801346509013383898287002697756818,1407653812149633609118475388380584841242868407057523907990⟩,
  ⟨2071487990410900417510695760507154153126876064740856621966071030193589038,2113890135728831032439016517241041023266594088392674247010⟩,
  ⟨-2560652811435059096671201851027477765034578774652339035968543394343772288,3098435502537734819477729231456384135385378102602224874486⟩,
  ⟨-858822834670204508356500107679099249578615890036456773054807649260897956,4443175634817820238702041773890387966774974009672386076186⟩,
  ⟨5615416477330071505745571521989946913333924173477604636678446969247835084,6247755986829651278675504951849104900344067146669978165476⟩,
  ⟨-4126369470730704509239690515267892698892674600445897160378449480046313240,8629211682552233326265739847055301398199565663138877312732⟩,
  ⟨-5953122486703305615983502351720661806214350011662003958840669170043754962,11725498095169858237128726185036416909050716945886202155498⟩,
  ⟨12262903538913512626219324034996973675436808449059796289531727716043774086,15698812095102639892829732984323832945515409794749034911120⟩,
  ⟨12319670454792876988398244427273158570676648622430967714807126368403632,20731911479199909895212991280770897490396605857941972709470⟩,
  ⟨-20259684410360439580031358503883989294475690757032911192598166919832123018,27038772444618779866976474154622207098705104182599832878420⟩,
  ⟨14505229813438576023303371760006100021354576113655687001622346228887173570,34858279376016696979321498469624506301595736161195095978098⟩,
  ⟨22593565463230492277272759512463590025096305998059446214818833737999929046,44459149249753371442853355847440611911778693132354378957826⟩,
  ⟨-37216887510926474198064757881698739443242923162052318726202378777341578668,56148684744587895283903530446626007885891013837041255441172⟩,
  ⟨-12693508125381227948078862812152839972122166696298060713086535410029365798,70255727422335219676804523076164163943538034188523246405936⟩,
  ⟨64232654267707828015431301753239764469321292104050056189283715175689855904,87161813372787929082934761423640610908648093605864036856518⟩,
  ⟨-15485581575798252312617519922943516260903473035863781222063865450665309674,107268036006452700699029336075466546491541129105310397321176⟩,
  ⟨-88034775126982886197059169216091555511210896343665812003158678076696418072,131029600779368519628184025671006257623940251852903537679842⟩,
  ⟨65838573664811017102736892174253118854977312752299870466937470965784463882,158937960627633230892957440687567397690709508308648940307536⟩,
  ⟨98017184886321560337128458372679515092181513256302892937706438781632791930,191515999726274950859241647411373883496456928687770200752916⟩,
  ⟨-138696506950730199141255574834296159177354241980354876209507255220687775228,229362503674258510100583903549289738055332426859648200778604⟩,
  ⟨-81547506100740317728106857651550727554104675032067025071889348069458910540,273069100038417350723614361528426485869564108972538279169522⟩,
  ⟨229791467588088487032255563803778726446200841529227213582010209959883116746,323347713775610739308403457315734830774500705089497036758506⟩,
  ⟨25377883900389157420166755895946690348658243764387098804150033778066047354,380872906159367857762217788400196724804375900383334298590712⟩,
  ⟨-329683023829333299016146400726248954252278712783415507313950585241422814872,446456697417517511478505719146182464078847637249418326820702⟩,
  ⟨82769303693877268683594605322468512064207199206086253202369764221931769542,520885647503129569424582662693487988891633635962121787969252⟩,
  ⟨423662642137427201120685325665323933259083123949676272494582553327596340910,605053134062893737747661782071548353432393440215860056609036⟩,
  ⟨-252594384878452287152059158958085395980958569203258207639230163439102149106,699893200004270406341544221102728816029590537182670551615624⟩])
private theorem b8OK : drive (row bv) b8Ks b7T = b8T := by decide +kernel
def bFinal : List Box := [
  ⟨311063418819667600000000000000000000000000000000000000000000,308536546715882⟩,
  ⟨-8942011417648315377088603261450000000000000000000000000,66812698091234122185330000000010187396033184045⟩,
  ⟨-621168707039004533428409251633126466742510978022994086000000,2203820205323187735808236154809154231727634115821⟩,
  ⟨-316290896376760427555717620359772630641527188504140888566918,35683472499034762994315857254213704664699136139068⟩,
  ⟨20347810328349587089156642632469583857047940458421934171108271,378442763501451014410749338815413084305097069522551⟩,
  ⟨-773243048338016538606842959232508420217527598890549537278537963,2960466835012139477383090157235162916102647767593833⟩,
  ⟨20142478988330082750839627694497266413982403895674792922343097194,18243495489520186207563830817757453491538192656958034⟩,
  ⟨-373664125522303613527296922167776380763603455194651538087771217254,92385249222776839636084568568343294660613715815832714⟩,
  ⟨5143409100756887714594633607527521573482145016929476518918293409922,396099277501035206957214637157280839892818422425271984⟩,
  ⟨-54126883618834064477317428117764986892211500042355784818903118192767,1470570357347770882325444354099802942338039936328596877⟩,
  ⟨445215723748397780446124046908965415748758691528984340199690380753684,4812786208051766161307019579818413285475821530399686170⟩,
  ⟨-2908804169542706709141747019510378659318916640014115275488833312000344,14090586505717349711971592942072120223101076641008716251⟩,
  ⟨15260189783688438090751123932674495477065297496538501613151511287909370,37370765252259873919229316401529785822291030516014828397⟩,
  ⟨-64640547044934769358810823276155350994370767443626138861437746070693628,90776862283022512284679283854437499147308458107238025438⟩,
  ⟨220858214751561198510246164537590799619587000263322083976391414349295691,203949542960361591854256032969184482071934739724739115684⟩,
  ⟨-602129551708168019285505616801227237721392884130825153267573354107974367,427604064385531804599886280262652608757652539259203445658⟩,
  ⟨1271848807648218177233157831153935530960014676029789565294038509437663090,843453639821156469255828329715638292344029859809479901171⟩,
  ⟨-1925346429058571265709063771828312231854729030775389954266441094754013368,1576847099890405415440355238000595480200204963266474689341⟩,
  ⟨1546603948047941712202723084853180850396581969104396476962547014555540372,2812554854148385496044965582333132967070954017737604337046⟩,
  ⟨1161332379798536074799549144026862876892075325289155273526961223960135737,4813933531539908041128943329491258845425491832293913188051⟩,
  ⟨-5713084738620788838888112824743212568808092556630645892840030505270881307,7944805371523121839535536857650903694792976677792878183622⟩,
  ⟨7472640564715199789347323960798899636516546693143523721243028337157069827,12692205479302503784420901107359632715252370323410903617889⟩,
  ⟨84433711897659314578738250985609451923289504507953855349684554376747893,19695849204956288560147735410080438706798895031771506233106⟩,
  ⟨-15284288844605038769694018096239498022879582545782205888633447027237388438,29780846380435201788008949074159535783532020682727309908169⟩,
  ⟨20175471736866073096478584921940432180699537348868194294515817222602912406,43985629243168647042859880482236099505201041163050492769262⟩,
  ⟨4608570664053617732353473450350673782248436541374918989871744250906303981,63599472787744671134417436654256344095162288038475773969835⟩,
  ⟨-42998474514526189351036639564037441021136156724211944205068183630478975620,90209077464604276576156156492206510289016832201035588809195⟩,
  ⟨36770180917123593482970567524568069236135954345371671389426003630887618491,125721676718418870730036211401825342702091742547792308359399⟩,
  ⟨40984261584055528026739479768879931510993401910131660793318468138604128629,172421097893001818305429088023690810524706128235838898503040⟩,
  ⟨-101878825942102289851770592586273056593706052047673422310533234256882547484,233020216193729221033068021436816387967597190685077010965584⟩,
  ⟨16534318362980645146296464253381986113919898547133403486613323834354309207,310664265115173767539282012024989725718746055653195240103173⟩,
  ⟨158803944055153314253973639105229471378329855040381111786628979391417287131,409045195940551345219456373842694833968676191507869307196810⟩,
  ⟨-147077484543750356234692374274015050943474255746458573865649813687151802551,532386814957236994867243444208985847514053694977750418950399⟩,
  ⟨-154997035450768259363993864555570968268973883232049853794563989068423138737,685511031365299915558843559456824226844800631870063865422705⟩,
  ⟨340472345956097276405104873777735507422570030774029718666882207239077232753,873957617579263777610562798516548122681073180941261283385026⟩,
  ⟨29884450135055495663004843091417123863428860225217254357224808005155319107,1103862980181269172745779269464035564883042370918994041058450⟩,
  ⟨-550404514966072324852832319748805935422960781311146275423066272177579750396,1382256719931351078060136237275720365595284341828881530402506⟩,
  ⟨267800272380568830705224738079656395356819046847614398264151454241193282487,1716853759047642193584863922133061201745550046971284693175345⟩,
  ⟨693917923017104225064365437666773505430423216587814173479989878059831107277,2116307590004628255395325805537176782206869136644253204114401⟩,
  ⟨-761836158695387383232428102943208154634504256957947994290370784244653094115,2590206656979990335201447450755389133045010619859529667343483⟩,
  ⟨-658755029365061056934534064854483465085617114161734624489394361933803384141,3148932537649034665954338511294826386735138275619517251590385⟩,
  ⟨1432758504359881771283165971971043415799566696377880161126375607203827644219,3804245774375442173394550950623090770235295936577903549955795⟩,
  ⟨317141790487275227657790896257086372743472121275420079614113246283609631272,4568447893929909227464616755341867087869313889220583702619782⟩,
  ⟨-2206820471156251027860280367012729320946382946369021746595263500803394934393,5455575854018314880821721961750510927880573227053851354011557⟩,
  ⟨456035169460000636750370340864511540530828296953999728131801889059877675943,6480215222778849947642691396885200231081118132027616364712229⟩,
  ⟨2950946485991815354126016004862540767545286239733139246951117273331184408071,7658697770603529500961334801733973695956111313580688951389451⟩,
  ⟨-1762886112145639812852968364718325654989603426938037894236378402318410684441,9008326358838720173013704833388341584866843118583832319128349⟩,
  ⟨-3474065892336770168352343546487066060981409257439808568066521523308017506842,10547668548434152089364836733637906387649942621131442626313649⟩]
private theorem bEnd : finishRow (row bv) b8T = bFinal := by decide +kernel
theorem bDone : ipoly bv HrBound.coeffs = readRow bFinal := by
  have hk : HrBound.coeffs = b8Ks ++ (b7Ks ++ (b6Ks ++ (b5Ks ++ (b4Ks ++ (b3Ks ++ (b2Ks ++ (b1Ks ++ (b0Ks)))))))) := by rfl
  rw [ipoly_as_drive, hk]
  simp only [drive_append, b0OK, b1OK, b2OK, b3OK, b4OK, b5OK, b6OK, b7OK, b8OK, bEnd]
#print axioms bDone
end A344388.HighMoment.Finite
end

-- HighCert.lean
section
namespace A344388.HighMoment.Finite
set_option maxRecDepth 16384
set_option maxHeartbeats 16000000
def compactC (j : ℕ) : Box :=
  if j < 48 then
    let kc := plus (il j) (readRow vFinal j)
    let bc := plus (bl j) (readRow bFinal j)
    byNat (plus (times kc (gm j)) (opp bc)) (16^j)
  else pt 0

def smallGood (i : ℕ) : Bool :=
  let b := isum (fun j => times (compactC j) (bin (48-j) (i-j))) (i+1)
  decide ((b.c + b.e) * 1000000000 ≤ (55882640 : ℤ) * S * bin 48 i)

theorem smallChecked : (List.range 49).all smallGood = true := by decide +kernel

theorem checked : (List.range 49).all good = true := by
  have h : rawC = compactC := by
    funext j
    unfold rawC compactC
    rw [vDone,bDone]
  have he : good = smallGood := by
    funext i
    unfold good bcCheck smallGood
    rw [h]
  rw [he]
  exact smallChecked

#print axioms checked
end A344388.HighMoment.Finite
end

-- HighRep.lean
section
namespace A344388.HighMoment
noncomputable section
open Finset

theorem Rep.weaken {f a r M N} (hf : Rep f a r M) (hMN : M ≤ N) : Rep f a r N :=
  ⟨hf.summ, hf.bound.trans hMN, hf.eval⟩

theorem Rep.add {f g a b r M N} (hf : Rep f a r M) (hg : Rep g b r N)
    (hr : 0 ≤ r) :
    Rep (fun x => f x + g x) (fun n => a n + b n) r (M + N) := by
  have hab := hf.summ.add hg.summ
  have hle (n : ℕ) : |a n + b n| * r^n ≤ |a n| * r^n + |b n| * r^n := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le ..) (pow_nonneg hr n)
  have hs := Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg hr n)) hle hab
  refine ⟨hs, ?_, ?_⟩
  · exact (hs.tsum_le_tsum hle hab).trans (by
      rw [hf.summ.tsum_add hg.summ]
      exact add_le_add hf.bound hg.bound)
  · intro x hx
    simpa only [add_mul] using (hf.eval x hx).add (hg.eval x hx)

theorem Rep.neg {f a r M} (hf : Rep f a r M) :
    Rep (fun x => -f x) (fun n => -a n) r M := by
  refine ⟨by simpa only [abs_neg] using hf.summ, by simpa only [abs_neg] using hf.bound, ?_⟩
  intro x hx
  simpa only [neg_mul] using (hf.eval x hx).neg

theorem Rep.sub {f g a b r M N} (hf : Rep f a r M) (hg : Rep g b r N)
    (hr : 0 ≤ r) :
    Rep (fun x => f x - g x) (fun n => a n - b n) r (M + N) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg hr

theorem Rep.scale {f a r M} (hf : Rep f a r M) (c : ℝ) :
    Rep (fun x => c * f x) (fun n => c * a n) r (|c| * M) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [abs_mul, mul_assoc] using hf.summ.mul_left |c|
  · simp only [abs_mul, mul_assoc, hf.summ.tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hf.bound (abs_nonneg c)
  · intro x hx
    simpa only [mul_assoc] using (hf.eval x hx).mul_left c

theorem Rep.const (c r : ℝ) : Rep (fun _ => c) (sConst c) r |c| := by
  have hasConst (d : ℝ) : HasSum (sConst d) d := by
    simpa [sConst] using (hasSum_single 0 (f := sConst d) (by
      intro b hb
      simp [sConst, hb]))
  have habs (n : ℕ) : |sConst c n| * r^n = sConst |c| n := by
    by_cases h : n = 0 <;> simp [sConst, h]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [habs] using (hasConst |c|).summable
  · simp only [habs, (hasConst |c|).tsum_eq, le_refl]
  · intro x hx
    have h (n : ℕ) : sConst c n * x^n = sConst c n := by
      by_cases h : n = 0 <;> simp [sConst, h]
    simpa only [h] using hasConst c

private theorem sMul_weight (a b : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    sMul a b n * x^n =
      ∑ j ∈ range (n+1), (a j * x^j) * (b (n-j) * x^(n-j)) := by
  rw [sMul, sum_mul]
  apply sum_congr rfl
  intro j hj
  have hle : j ≤ n := by simpa [mem_range_succ_iff] using hj
  calc
    a j * b (n-j) * x^n = a j * b (n-j) * (x^j * x^(n-j)) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    _ = _ := by ring

private theorem Rep.norm_summable_at {f a r M} (hf : Rep f a r M) {x : ℝ}
    (hx : |x| ≤ r) : Summable (fun n => ‖a n * x^n‖) := by
  apply hf.summ.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx n) (abs_nonneg _)

theorem Rep.mul {f g a b r M N} (hf : Rep f a r M) (hg : Rep g b r N)
    (hr : 0 ≤ r) :
    Rep (fun x => f x * g x) (sMul a b) r (M * N) := by
  let ar := fun n => |a n| * r^n
  let br := fun n => |b n| * r^n
  have nonneg_ar (n : ℕ) : 0 ≤ ar n := mul_nonneg (abs_nonneg _) (pow_nonneg hr _)
  have nonneg_br (n : ℕ) : 0 ≤ br n := mul_nonneg (abs_nonneg _) (pow_nonneg hr _)
  have ha : Summable (fun n => ‖ar n‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (nonneg_ar _)] using hf.summ
  have hb : Summable (fun n => ‖br n‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (nonneg_br _)] using hg.summ
  have hmajor : HasSum (sMul ar br) ((∑' n, ar n) * ∑' n, br n) :=
    hasSum_sum_range_mul_of_summable_norm ha hb
  have hle (n : ℕ) : |sMul a b n| * r^n ≤ sMul ar br n := by
    rw [← abs_of_nonneg (pow_nonneg hr n), ← abs_mul, sMul_weight, sMul]
    refine (abs_sum_le_sum_abs ..).trans_eq ?_
    apply sum_congr rfl
    intro j _
    simp only [abs_mul, abs_pow, abs_of_nonneg hr, ar, br]
  have hs := hmajor.summable.of_nonneg_of_le
    (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg hr n)) hle
  refine ⟨hs, ?_, ?_⟩
  · refine (hs.tsum_le_tsum hle hmajor.summable).trans ?_
    rw [hmajor.tsum_eq]
    exact mul_le_mul hf.bound hg.bound (tsum_nonneg nonneg_br)
      ((tsum_nonneg nonneg_ar).trans hf.bound)
  · intro x hx
    have hc := hasSum_sum_range_mul_of_summable_norm
      (hf.norm_summable_at hx.le) (hg.norm_summable_at hx.le)
    rw [(hf.eval x hx).tsum_eq, (hg.eval x hx).tsum_eq] at hc
    simpa only [sMul_weight] using hc

private def clBound : List ℤ → ℕ × ℕ
  | [] => (0, 0)
  | k::ks => let z := clBound ks; (k.natAbs + 4 * z.1 + z.2, z.1)

private theorem cl_rep {f a r} (hr : 0 ≤ r) (hf : Rep f a r 2) (ks : List ℤ) :
    Rep (fun x => (HrBound.cl (f x) ks).1) (sCl a ks).1 r ((clBound ks).1 / 10^16) ∧
      Rep (fun x => (HrBound.cl (f x) ks).2) (sCl a ks).2 r ((clBound ks).2 / 10^16) := by
  induction ks with
  | nil =>
    have hseq : sConst 0 = (0 : ℕ → ℝ) := by
      funext n
      by_cases hn : n = 0 <;> simp [sConst, hn]
    have h0 : Rep (fun _ => 0) 0 r 0 := by
      simpa only [hseq, abs_zero] using Rep.const 0 r
    exact ⟨by simpa [HrBound.cl, sCl, clBound] using h0,
      by simpa [HrBound.cl, sCl, clBound] using h0⟩
  | cons k ks ih =>
    constructor
    · have h :=
        (((Rep.const ((k : ℝ) / 10^16) r).add ((hf.mul ih.1 hr).scale 2) hr).sub ih.2 hr)
      have habs : |((k : ℝ) / 10^16)| = (k.natAbs : ℝ) / 10^16 := by
        rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 10^16), Nat.cast_natAbs, Int.cast_abs]
      have hb :
          |(k : ℝ) / 10^16| + |(2 : ℝ)| * (2 * (((clBound ks).1 : ℝ) / 10^16)) +
              ((clBound ks).2 : ℝ) / 10^16 = ((clBound (k::ks)).1 : ℝ) / 10^16 := by
        simp only [habs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), clBound,
          Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        ring
      simpa only [HrBound.cl, sCl, ← hb, mul_assoc] using h
    · simpa only [HrBound.cl, sCl, clBound] using ih.1

theorem poly_rep_of_two {f a r} (hr : 0 < r) (hf : Rep f a r 2) :
    Rep (fun x => HrBound.poly (f x) HrBound.coeffs) (sPoly a HrBound.coeffs) r (10^17) := by
  have hcl := cl_rep hr.le hf HrBound.coeffs
  have h := (hf.mul hcl.1 hr.le).sub hcl.2 hr.le
  apply h.weaken
  have hn : 2 * (clBound HrBound.coeffs).1 + (clBound HrBound.coeffs).2 ≤ 10^33 := by
    decide +kernel
  have hc : (2 : ℝ) * ((clBound HrBound.coeffs).1 : ℝ) +
      ((clBound HrBound.coeffs).2 : ℝ) ≤ (10 : ℝ)^33 := by exact_mod_cast hn
  linarith

theorem poly_rep {f a r} (hr : 0 < r) (hf : Rep f a r (17/10)) :
    Rep (fun x => HrBound.poly (f x) HrBound.coeffs) (sPoly a HrBound.coeffs) r (10^17) :=
  poly_rep_of_two hr (hf.weaken (by norm_num))

theorem Rep.remainderAt {f a r M} (hf : Rep f a r M) (hr : 0 < r) {x : ℝ}
    (hx : |x| < r) (k : ℕ) :
    |f x - ∑ n ∈ range k, a n * x^n| ≤ M * (|x| / r)^k := by
  have hxsum := (hf.eval x hx).summable
  have habs := hf.norm_summable_at hx.le
  have habs_tail := (summable_nat_add_iff k).2 habs
  have hnorm := norm_tsum_le_tsum_norm habs_tail
  rw [Real.norm_eq_abs] at hnorm
  have hr_tail := (summable_nat_add_iff k).2 hf.summ
  have hq0 : 0 ≤ |x| / r := div_nonneg (abs_nonneg _) hr.le
  have hq1 : |x| / r ≤ 1 := (div_le_one hr).2 hx.le
  rw [← (hf.eval x hx).tsum_eq, ← hxsum.sum_add_tsum_nat_add k, add_sub_cancel_left]
  refine hnorm.trans ?_
  have hbound (n : ℕ) :
      ‖a (n+k) * x^(n+k)‖ ≤ (|a (n+k)| * r^(n+k)) * (|x| / r)^k := by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc
      |a (n+k)| * |x|^(n+k) = (|a (n+k)| * r^(n+k)) * (|x| / r)^(n+k) := by
        rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hr.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1 (by omega))
        (mul_nonneg (abs_nonneg _) (pow_nonneg hr.le _))
  refine (habs_tail.tsum_le_tsum hbound (hr_tail.mul_right _)).trans ?_
  rw [hr_tail.tsum_mul_right]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hq0 _)
  refine le_trans ?_ hf.bound
  rw [← hf.summ.sum_add_tsum_nat_add k]
  exact le_add_of_nonneg_left (sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hr.le _)))

theorem Rep.remainder {f a r M} (hf : Rep f a r M) (hr : 0 < r) {x : ℝ}
    (hx : |x| < r) :
    |f x - ∑ n ∈ range 48, a n * x^n| ≤ M * (|x| / r)^48 :=
  hf.remainderAt hr hx 48

#print axioms Rep.add
#print axioms poly_rep
#print axioms Rep.remainder

end
end A344388.HighMoment
end

-- HighOuter.lean
section
namespace A344388.HighMoment
noncomputable section
open Finset

def highK (x : ℝ) : ℝ :=
  Real.log (Real.sqrt (1+x^2)) + HrBound.hr |Real.arctan x|

def baseline (u : ℝ) : ℝ :=
  Real.log (Real.sqrt (1+u^2)) + HrBound.hr (Real.pi/2 - Real.arctan u)

theorem continuous_highK : Continuous highK := by
  have hs : Continuous (fun x : ℝ => Real.sqrt (1+x^2)) :=
    Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))
  exact (hs.log (fun x => (Real.sqrt_pos.2 (by positivity)).ne')).add
    (HrBound.continuous_hr.comp (continuous_abs.comp Real.continuous_arctan))

private theorem abs_highK (x : ℝ) : |highK x| ≤ 1 + |x| := by
  have hlow : 1 ≤ Real.sqrt (1+x^2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg x])
  have hupp : Real.sqrt (1+x^2) ≤ 1 + |x| :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_abs x, abs_nonneg x]⟩
  have hlog : |Real.log (Real.sqrt (1+x^2))| ≤ |x| := by
    rw [abs_of_nonneg (Real.log_nonneg hlow)]
    have hpos : 0 < Real.sqrt (1+x^2) := by positivity
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hangle : |Real.arctan x| ≤ Real.pi/2 :=
    abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩
  have hhr := HrBound.hr_bounded |Real.arctan x| ⟨abs_nonneg _, hangle⟩
  unfold highK
  exact (abs_add_le ..).trans (by linarith)

theorem global_error
    (hV : Rep (fun w => 4 * Real.arctan (1+w) / Real.pi - 1) centerV 1 (17/10))
    (hL : Rep (fun w => Real.log (Real.sqrt (1+(1+w)^2))) centerL 1 4)
    (w : ℝ) :
    |highK (1+w) - ∑ n ∈ range 48, (centerL n + sPoly centerV HrBound.coeffs n) * w^n| ≤
      (10:ℝ)^18 * w^48 := by
  have hP := hL.add (poly_rep (by norm_num) hV) (by norm_num)
  have hEven : |w|^48 = w^48 := by
    rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ w^48)]
  by_cases hw : |w| < 1
  · have harctan : 0 ≤ Real.arctan (1+w) := Real.arctan_nonneg.2
      (by linarith [(abs_lt.mp hw).1])
    rw [highK, abs_of_nonneg harctan, HrBound.hr]
    have herr := hP.remainder (by norm_num) hw
    simp only [div_one, hEven] at herr
    exact herr.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  · let a := fun n => centerL n + sPoly centerV HrBound.coeffs n
    have hw1 : 1 ≤ |w| := le_of_not_gt hw
    have h1 : (1:ℝ) ≤ |w|^48 := one_le_pow₀ hw1
    have hw48 : |w| ≤ |w|^48 := by
      simpa only [pow_one] using pow_le_pow_right₀ hw1 (show 1 ≤ 48 by decide)
    have hsum : Summable (fun n => |a n|) := by simpa [a] using hP.summ
    have hbound : (∑' n, |a n|) ≤ 4 + (10:ℝ)^17 := by simpa [a] using hP.bound
    have hfinite := (hsum.sum_le_tsum (range 48) (fun n _ => abs_nonneg (a n))).trans hbound
    have hpoly : |∑ n ∈ range 48, a n * w^n| ≤ (4 + (10:ℝ)^17) * |w|^48 := by
      refine (abs_sum_le_sum_abs ..).trans ?_
      calc
        _ ≤ ∑ n ∈ range 48, |a n| * |w|^48 := by
          apply sum_le_sum
          intro n hn
          rw [abs_mul, abs_pow]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hw1 (Nat.le_of_lt (mem_range.mp hn))) (abs_nonneg _)
        _ = (∑ n ∈ range 48, |a n|) * |w|^48 := by rw [sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hfinite (by positivity)
    have hk : |highK (1+w)| ≤ 3 * |w|^48 := by
      have htri : |(1:ℝ)+w| ≤ 1+|w| := by simpa using abs_add_le (1:ℝ) w
      have hk' := abs_highK (1+w)
      linarith
    change |highK (1+w) - ∑ n ∈ range 48, a n * w^n| ≤ _
    rw [← hEven]
    have htri : |highK (1+w) - ∑ n ∈ range 48, a n * w^n| ≤
        |highK (1+w)| + |∑ n ∈ range 48, a n * w^n| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        abs_sub_le (highK (1+w)) 0 (∑ n ∈ range 48, a n * w^n)
    refine htri.trans ((add_le_add hk hpoly).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem baseline_error {a b : ℕ → ℝ}
    (hV : Rep (fun u => 4 * (Real.pi/2 - Real.arctan u) / Real.pi - 1) a (1/3) (17/10))
    (hL : Rep (fun u => Real.log (Real.sqrt (1+u^2))) b (1/3) 4)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/16) :
    |baseline u - ∑ n ∈ range 48, (b n + sPoly a HrBound.coeffs n) * u^n| ≤ 1/4000000000 := by
  have hr : 0 < (1:ℝ)/3 := by norm_num
  have hP := hL.add (poly_rep hr hV) hr.le
  change |(Real.log (Real.sqrt (1+u^2)) + HrBound.poly
    (4 * (Real.pi/2 - Real.arctan u) / Real.pi - 1) HrBound.coeffs) -
    ∑ n ∈ range 48, (b n + sPoly a HrBound.coeffs n) * u^n| ≤ _
  have hu_lt : |u| < (1:ℝ)/3 := by
    rw [abs_of_nonneg hu]
    linarith
  have hu_ratio : |u| / ((1:ℝ)/3) ≤ 3/16 := by
    rw [abs_of_nonneg hu]
    linarith
  refine (hP.remainder hr hu_lt).trans ?_
  calc
    _ ≤ (4 + (10:ℝ)^17) * ((3:ℝ)/16)^48 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu_ratio 48) (by positivity)
    _ ≤ 1/4000000000 := by norm_num

#print axioms continuous_highK
#print axioms global_error
#print axioms baseline_error

end
end A344388.HighMoment
end

-- HighLogDeriv.lean
section
open Complex Finset
namespace A344388.HighMoment

theorem log_one_add_norm {z : ℂ} (hz : ‖z‖≤708/1000) :
    ‖Complex.log (1+z)‖ ≤ 127/100 := by
  let r : ℝ := 708/1000
  have hr : 0 ≤ r := by norm_num [r]
  have hlt : ‖z‖<1 := hz.trans_lt (by norm_num)
  have hrest := Complex.norm_log_sub_logTaylor_le 4 hlt
  have hrest' : ‖Complex.log (1+z) - Complex.logTaylor 5 z‖ ≤ r^5*(1-r)⁻¹/5 := by
    apply hrest.trans
    norm_num
    have h1 := pow_le_pow_left₀ (norm_nonneg z) hz 5
    have h2 : (1-‖z‖)⁻¹ ≤ (1-r)⁻¹ :=
      inv_anti₀ (by norm_num [r]) (sub_le_sub_left hz 1)
    have hh := div_le_div_of_nonneg_right
      (mul_le_mul h1 h2 (inv_nonneg.mpr (sub_nonneg.mpr hlt.le)) (pow_nonneg hr 5))
      (show (0:ℝ) ≤ 5 by norm_num)
    norm_num [r] at hh
    exact hh
  have hp (j : ℕ) : ‖z^j‖ ≤ r^j := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg z) hz j
  have hpoly : ‖Complex.logTaylor 5 z‖≤ r+r^2/2+r^3/3+r^4/4 := by
    rw [show Complex.logTaylor 5 z=z-z^2/2+z^3/3-z^4/4 by
      norm_num [Complex.logTaylor_succ,Complex.logTaylor_zero] <;> ring]
    have h3 : ‖z^3/3‖ ≤ r^3/3 := by
      rw [norm_div,show ‖(3:ℂ)‖=3 by norm_num]
      exact div_le_div_of_nonneg_right (hp 3) (by norm_num)
    have h2 : ‖z^2/2‖ ≤ r^2/2 := by
      rw [norm_div,show ‖(2:ℂ)‖=2 by norm_num]
      exact div_le_div_of_nonneg_right (hp 2) (by norm_num)
    have h4 : ‖z^4/4‖ ≤ r^4/4 := by
      rw [norm_div,show ‖(4:ℂ)‖=4 by norm_num]
      exact div_le_div_of_nonneg_right (hp 4) (by norm_num)
    linarith [norm_sub_le (z-z^2/2+z^3/3) (z^4/4),norm_add_le (z-z^2/2) (z^3/3),norm_sub_le z (z^2/2)]
  have h := norm_sub_le (Complex.log (1+z) - Complex.logTaylor 5 z) (-Complex.logTaylor 5 z)
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at h
  have ht := h.trans (add_le_add hrest' hpoly)
  exact ht.trans (by norm_num [r])

#print axioms log_one_add_norm
end A344388.HighMoment

namespace A344388.HighMoment

noncomputable def logP (w : ℂ) := Complex.log (1 + ((1+I)/2)*w)
noncomputable def logM (w : ℂ) := Complex.log (1 + ((1-I)/2)*w)
noncomputable def centerCheb (w : ℂ) := (2/((Real.pi:ℂ)*I))*(logP w - logM w)

private theorem coeff_norm (sign : ℝ) (h : sign^2=1) :
    ‖(1+(sign:ℂ)*I)/2‖≤708/1000 := by
  rw [norm_div, show ‖(2:ℂ)‖ = 2 by norm_num,
    Complex.norm_def]
  have he : Complex.normSq (1+(sign:ℂ)*I) = 2 := by
    simp [Complex.normSq_apply]
    nlinarith
  rw [he]
  apply (div_le_iff₀ (by norm_num)).2
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

theorem centerCheb_bound (w : ℂ) (hw : ‖w‖ ≤ 1) : ‖centerCheb w‖ ≤ 162/100 := by
  have hm (a : ℂ) (ha : ‖a‖ ≤ 708/1000) : ‖a*w‖ ≤ 708/1000 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hw).trans ha
  have hp : ‖logP w‖ ≤ 127/100 := by
    apply log_one_add_norm (hm _ _)
    simpa using coeff_norm 1 (by norm_num)
  have hn : ‖logM w‖ ≤ 127/100 := by
    apply log_one_add_norm (hm _ _)
    simpa [sub_eq_add_neg] using coeff_norm (-1) (by norm_num)
  unfold centerCheb
  rw [norm_mul,norm_div,norm_mul,Complex.norm_I,mul_one,
    show ‖(2:ℂ)‖=2 by norm_num,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  have hx : ‖logP w - logM w‖ ≤ 254/100 := by linarith [norm_sub_le (logP w) (logM w)]
  have hm' := mul_le_mul_of_nonneg_left hx (show 0 ≤ (2:ℝ)/Real.pi by positivity)
  apply hm'.trans
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ Real.pi_pos).2 (by nlinarith [Real.pi_gt_d2])

#print axioms centerCheb_bound
end A344388.HighMoment


namespace A344388.HighMoment
open Set

private theorem log_linear_deriv (a w : ℂ) (h : ‖a*w‖ < 1) :
    HasDerivAt (fun z : ℂ => Complex.log (1+a*z)) (a/(1+a*w)) w := by
  have hA : HasDerivAt (fun z : ℂ => 1+a*z) a w := by
    simpa using ((hasDerivAt_id w).const_mul a).const_add 1
  exact hA.clog (Complex.mem_slitPlane_of_norm_lt_one h)

noncomputable def expandLogQuad (w : ℂ) : ℂ :=
  (Real.log (2:ℝ):ℂ)/2 + (logP w + logM w)/2

private theorem disk_halves (w : ℂ) (h : ‖w‖≤1) :
    ‖((1+I)/2)*w‖ < 1 ∧ ‖((1-I)/2)*w‖ < 1 := by
  have h₁ : ‖(1+I)/2‖≤708/1000 := by simpa using coeff_norm 1 (by norm_num)
  have h₂ : ‖(1-I)/2‖≤708/1000 := by simpa [sub_eq_add_neg] using coeff_norm (-1) (by norm_num)
  constructor <;> rw [norm_mul] <;>
    exact (mul_le_of_le_one_right (norm_nonneg _) h).trans_lt (lt_of_le_of_lt (by assumption) (by norm_num))

theorem centerCheb_deriv (w : ℂ) (hw : ‖w‖≤1) :
    HasDerivAt centerCheb (4/((Real.pi:ℂ)*(1+(1+w)^2))) w := by
  let a : ℂ := (1+I)/2
  let b : ℂ := (1-I)/2
  have hh := disk_halves w hw
  have hh₁ : 1+a*w ≠ 0 := Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one hh.1)
  have hh₂ : 1+b*w ≠ 0 := Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one hh.2)
  have he₂ : 1+(1+w)^2 = 2*((1+a*w)*(1+b*w)) := by
    dsimp [a,b]; ring_nf; simp [Complex.I_sq]; ring
  have hden : 1+(1+w)^2 ≠ 0 := he₂ ▸ mul_ne_zero (by norm_num) (mul_ne_zero hh₁ hh₂)
  have hPi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hp := log_linear_deriv a w hh.1
  have hm := log_linear_deriv b w hh.2
  have hd := (hp.sub hm).const_mul (2/((Real.pi:ℂ)*I))
  change HasDerivAt centerCheb ((2/((Real.pi:ℂ)*I)) * (a/(1+a*w)-b/(1+b*w))) w at hd
  have he : (2/((Real.pi:ℂ)*I)) * (a/(1+a*w)-b/(1+b*w)) =
      4/((Real.pi:ℂ)*(1+(1+w)^2)) := by
    have hdif : a/(1+a*w)-b/(1+b*w) = (a-b)/((1+a*w)*(1+b*w)) := by
      rw [div_sub_div _ _ hh₁ hh₂]
      congr 1
      ring
    have hab : a-b=I := by dsimp [a,b]; ring
    rw [he₂,hdif,hab]
    field_simp [hPi, Complex.I_ne_zero,hh₁,hh₂]
    ring
  rwa [he] at hd

#print axioms centerCheb_deriv
end A344388.HighMoment
end

-- HighSeriesCore.lean
section
open Complex

namespace A344388.HighMoment

private noncomputable def c : ℂ := (1 + I) / 2

private theorem re_linear (x : ℝ) : (1 + c * (x : ℂ)).re = 1 + x / 2 := by
  norm_num [c, Complex.div_re, Complex.normSq_apply, Complex.mul_re] 
  ring

private theorem im_linear (x : ℝ) : (1 + c * (x : ℂ)).im = x / 2 := by
  norm_num [c, Complex.div_im, Complex.normSq_apply, Complex.mul_im] 
  ring

private theorem pos_re_linear {x : ℝ} (hx : |x| ≤ 1) : 0 < (1 + c * (x : ℂ)).re := by
  rw [re_linear]
  linarith [(abs_le.mp hx).1]

theorem logP_im_real {x : ℝ} (hx : |x| ≤ 1) :
    (logP (x : ℂ)).im = Real.arctan (1+x) - Real.pi / 4 := by
  change (Complex.log (1 + c * (x : ℂ))).im = _
  rw [Complex.log_im]
  have hp := pos_re_linear hx
  have harg := (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hp))
  have ht := Real.arctan_tan (abs_lt.mp harg).1 (abs_lt.mp harg).2
  rw [Complex.tan_arg, re_linear, im_linear] at ht
  rw [← ht]
  have hden : 0 < 1 + x/2 := by linarith [(abs_le.mp hx).1]
  have hlt : (x / 2 / (1 + x / 2)) * 1 < 1 := by
    rw [mul_one, div_lt_one hden]
    linarith
  have hc := Real.arctan_add hlt
  rw [Real.arctan_one] at hc
  have harg' : (x / 2 / (1 + x / 2) + 1) / (1 - x / 2 / (1 + x / 2) * 1) = 1+x := by
    have hh : 1 - x / 2 / (1 + x / 2) * 1 ≠ 0 := by linarith
    apply (div_eq_iff hh).2
    have h₂ : (2:ℝ)+x ≠ 0 := by linarith [(abs_le.mp hx).1]
    field_simp [hden.ne', h₂]
    ring
  rw [harg'] at hc
  linarith

theorem logP_re_real (x : ℝ) :
    Real.log 2 / 2 + (logP (x : ℂ)).re = Real.log (Real.sqrt (1+(1+x)^2)) := by
  change _ + (Complex.log (1 + c * (x : ℂ))).re = _
  rw [Complex.log_re, Complex.norm_def, Complex.normSq_apply, re_linear, im_linear]
  have hq : 0 < 1 + (1+x)^2 := by positivity
  have hh : (1+x/2)*(1+x/2) + (x/2)*(x/2) = (1+(1+x)^2)/2 := by ring
  rw [hh, Real.log_sqrt (by positivity), Real.log_sqrt hq.le, Real.log_div hq.ne' (by norm_num)]
  ring

private theorem logM_eq_conj_logP {x : ℝ} (hx : |x| ≤ 1) :
    logM (x : ℂ) = starRingEnd ℂ (logP (x : ℂ)) := by
  have ha : (1 + c * (x : ℂ)).arg ≠ Real.pi := fun h =>
    (Complex.arg_eq_pi_iff.mp h).1.not_gt (pos_re_linear hx)
  change logM (x : ℂ) = starRingEnd ℂ (Complex.log (1 + c * (x : ℂ)))
  rw [← Complex.log_conj _ ha]
  have htwo : starRingEnd ℂ (2:ℂ) = 2 := by
    rw [show (2:ℂ) = 1+1 by norm_num, map_add, map_one]
  simp [logM, c, htwo, sub_eq_add_neg]

theorem centerCheb_real {x : ℝ} (hx : |x| ≤ 1) :
    centerCheb (x : ℂ) = ((4 * Real.arctan (1+x) / Real.pi - 1 : ℝ) : ℂ) := by
  rw [centerCheb, logM_eq_conj_logP hx]
  have hdiff : logP (x : ℂ) - starRingEnd ℂ (logP (x : ℂ)) =
      ((2 * (logP (x : ℂ)).im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, two_mul]
  rw [hdiff, logP_im_real hx]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hpi, Complex.I_ne_zero]
  ring

theorem expandLogQuad_real {x : ℝ} (hx : |x| ≤ 1) :
    expandLogQuad (x : ℂ) = ((Real.log (Real.sqrt (1+(1+x)^2)) : ℝ) : ℂ) := by
  rw [expandLogQuad, logM_eq_conj_logP hx, ← logP_re_real]
  have hadd : logP (x : ℂ) + starRingEnd ℂ (logP (x : ℂ)) =
      ((2 * (logP (x : ℂ)).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [two_mul]
  rw [hadd]
  push_cast
  ring

#print axioms centerCheb_real
#print axioms expandLogQuad_real

end A344388.HighMoment
end

-- HighSeries.lean
section
open Complex Finset

namespace A344388.HighMoment

private noncomputable def seriesCenter : ℂ := (1 + I)/2
private noncomputable def raw (n : ℕ) : ℂ := seriesCenter * (-seriesCenter)^n

private theorem c_eq : seriesCenter = ⟨1/2,1/2⟩ := by
  apply Complex.ext <;> norm_num [seriesCenter, Complex.div_re, Complex.div_im, Complex.normSq_apply]

private theorem raw_succ (n : ℕ) : raw (n+1) = -seriesCenter * raw n := by
  simp only [raw, pow_succ]
  ring

private theorem raw_recur (n : ℕ) : raw (n+2) = -raw (n+1) - raw n / 2 := by
  have hc : (-seriesCenter)^2 = seriesCenter - 1/2 := by
    apply Complex.ext <;>
      norm_num [c_eq, pow_two, Complex.mul_re, Complex.mul_im, Complex.div_re,
        Complex.div_im, Complex.normSq_apply]
  rw [raw_succ (n+1), raw_succ n, ← mul_assoc, ← pow_two, hc]
  ring

private theorem raw_im (n : ℕ) : (raw n).im = A n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [raw, c_eq, A]
  | one =>
    rw [raw_succ 0]
    norm_num [raw, c_eq, A, Complex.mul_im]
  | more n h0 h1 =>
    rw [raw_recur]
    have hc : (2:ℂ) = ((2:ℝ):ℂ) := by norm_num
    rw [hc]
    simp only [Complex.sub_im, Complex.neg_im, Complex.div_ofReal_im, h0, h1, A]

private theorem raw_re (n : ℕ) :
    (raw n).re = A n + (if n=0 then 0 else A (n-1)) := by
  cases n with
  | zero => norm_num [raw,c_eq,A]
  | succ n =>
    rw [← raw_im (n+1)]
    simp only [Nat.succ_ne_zero, if_false, Nat.succ_sub_one, ← raw_im n, raw_succ n]
    simp [c_eq, Complex.mul_im, Complex.mul_re]
    ring

private theorem c_norm : ‖seriesCenter‖ ≤ 3/4 := by
  rw [Complex.norm_def, Complex.normSq_apply, c_eq]
  exact (Real.sqrt_le_left (by norm_num)).2 (by norm_num)

private theorem raw_norm (n : ℕ) : ‖raw n‖ ≤ (3/4:ℝ)^(n+1) := by
  simpa [raw, norm_mul, norm_pow, pow_succ, mul_comm]
    using pow_le_pow_left₀ (norm_nonneg seriesCenter) c_norm (n+1)

private theorem raw_hasSum (x : ℝ) (hx : |x| ≤ 1) :
    HasSum (fun n : ℕ => raw n / ((n:ℂ)+1) * (x:ℂ)^(n+1)) (logP (x:ℂ)) := by
  have hz : ‖(-seriesCenter) * (x:ℂ)‖ < 1 := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact ((mul_le_of_le_one_right (norm_nonneg seriesCenter) hx).trans c_norm).trans_lt (by norm_num)
  have hs := (Complex.hasSum_taylorSeries_neg_log' hz).neg
  have he (n : ℕ) : raw n / ((n:ℂ)+1) * (x:ℂ)^(n+1) =
      -(((-seriesCenter) * (x:ℂ))^(n+1)/((n:ℂ)+1)) := by
    simp only [mul_pow, pow_succ (-seriesCenter), raw]
    ring
  have hlog : 1 - (-seriesCenter) * (x:ℂ) = 1 + seriesCenter * (x:ℂ) := by ring
  simpa only [he, neg_neg, hlog, logP, ← show seriesCenter = (1+I)/2 from rfl] using hs

private theorem raw_im_hasSum (x : ℝ) (hx : |x| ≤ 1) :
    HasSum (fun n : ℕ => A n / ((n:ℝ)+1) * x^(n+1)) (logP (x:ℂ)).im := by
  convert Complex.imCLM.hasSum (raw_hasSum x hx) using 1
  · funext n
    change _ = ((raw n / ((n:ℂ)+1)) * (x:ℂ)^(n+1)).im
    have hc : (n:ℂ)+1 = (((n:ℝ)+1:ℝ):ℂ) := by push_cast; rfl
    rw [hc, ← Complex.ofReal_pow]
    simp only [Complex.im_mul_ofReal, Complex.div_ofReal_im, raw_im]
  · simp

private theorem raw_re_hasSum (x : ℝ) (hx : |x| ≤ 1) :
    HasSum (fun n : ℕ => (A n + (if n=0 then 0 else A (n-1))) / ((n:ℝ)+1) * x^(n+1))
      (logP (x:ℂ)).re := by
  convert Complex.reCLM.hasSum (raw_hasSum x hx) using 1
  · funext n
    change _ = ((raw n / ((n:ℂ)+1)) * (x:ℂ)^(n+1)).re
    have hc : (n:ℂ)+1 = (((n:ℝ)+1:ℝ):ℂ) := by push_cast; rfl
    rw [hc, ← Complex.ofReal_pow]
    simp only [Complex.re_mul_ofReal, Complex.div_ofReal_re, raw_re]
  · simp

private theorem hasSum_head {f : ℕ → ℝ} {y : ℝ} (h : HasSum (fun n => f (n+1)) y) :
    HasSum f (f 0+y) := by
  simpa [add_comm] using (hasSum_nat_add_iff 1).mp h

private theorem hasSum_realGeom :
    HasSum (fun n : ℕ => (3/4:ℝ)^n) 4 := by
  convert hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 3/4 by norm_num) (show (3/4:ℝ)<1 by norm_num)
    using 1
  norm_num

private theorem abs_rawDiv_le {u : ℝ} {n : ℕ} (hu : |u| ≤ ‖raw n‖) :
    |u / ((n:ℝ)+1)| ≤ (3/4:ℝ)^(n+1) / ((n:ℝ)+1) := by
  have hp : 0 < (n:ℝ)+1 := by positivity
  rw [abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right (hu.trans (raw_norm n)) hp.le

private theorem centerL_eval (x : ℝ) (hx : |x| < 1) :
    HasSum (fun n : ℕ => centerL n * x^n) (Real.log (Real.sqrt (1+(1+x)^2))) := by
  have h := hasSum_head (f := fun n => centerL n * x^n) (raw_re_hasSum x hx.le)
  simpa [centerL, logP_re_real] using h

private theorem centerV_eval (x : ℝ) (hx : |x| < 1) :
    HasSum (fun n : ℕ => centerV n * x^n) (4 * Real.arctan (1+x) / Real.pi - 1) := by
  have h := (raw_im_hasSum x hx.le).mul_left (4/Real.pi)
  have h' : HasSum (fun n : ℕ => centerV (n+1) * x^(n+1))
      ((4/Real.pi) * (logP (x:ℂ)).im) := by
    simpa only [centerV, mul_div_assoc, mul_assoc] using h
  have hh := hasSum_head (f := fun n => centerV n * x^n) h'
  rw [logP_im_real hx.le] at hh
  have he : centerV 0 * x^0 + 4 / Real.pi * (Real.arctan (1 + x) - Real.pi / 4) =
      4 * Real.arctan (1 + x) / Real.pi - 1 := by
    simp only [centerV, pow_zero, mul_one, zero_add]
    field_simp [Real.pi_ne_zero]
  rwa [he] at hh

theorem centerL_rep : Rep (fun w => Real.log (Real.sqrt (1+(1+w)^2))) centerL 1 4 := by
  have hg : HasSum (fun n : ℕ => (3/4:ℝ)^(n+1)) 3 := by
    simpa only [pow_succ, show (4:ℝ)*(3/4)=3 by norm_num]
      using hasSum_realGeom.mul_right (3/4:ℝ)
  have hle (n : ℕ) : |centerL (n+1)| ≤ (3/4:ℝ)^(n+1) := by
    simp only [centerL, ← raw_re]
    exact (abs_rawDiv_le (Complex.abs_re_le_norm (raw n))).trans
      (div_le_self (by positivity) (by have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n; linarith))
  have hs := hg.summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle
  have h := hasSum_head (f := fun n => |centerL n|) hs.hasSum
  refine ⟨?_, ?_, centerL_eval⟩
  · simpa using h.summable
  · simp only [one_pow, mul_one]
    rw [h.tsum_eq]
    have hb := hs.tsum_le_tsum hle hg.summable
    rw [hg.tsum_eq] at hb
    have hl₀ : 0 ≤ Real.log (2:ℝ) := Real.log_nonneg (by norm_num)
    have hl₁ : Real.log (2:ℝ) < 1 := by
      have hh := Real.log_lt_sub_one_of_pos (show 0 < (2:ℝ) by norm_num) (by norm_num)
      norm_num at hh
      exact hh
    rw [show |centerL 0| = Real.log 2/2 by
      rw [centerL, abs_of_nonneg (div_nonneg hl₀ (by norm_num : (0:ℝ) ≤ 2))]]
    linarith

theorem centerV_rep : Rep (fun w => 4 * Real.arctan (1+w) / Real.pi - 1) centerV 1 (17/10) := by
  let f (n : ℕ) := |A n / ((n:ℝ) + 1)|
  have hg : HasSum (fun n : ℕ => (3/4:ℝ)^(n+3)/3) (9/16) := by
    rw [← show (4:ℝ)*((3/4:ℝ)^3)/3=9/16 by norm_num]
    simpa only [pow_add]
      using (hasSum_realGeom.mul_right ((3/4:ℝ)^3)).div_const 3
  have hle (n : ℕ) : f (n+2) ≤ (3/4:ℝ)^(n+3)/3 := by
    dsimp [f]
    rw [← raw_im]
    exact (abs_rawDiv_le (Complex.abs_im_le_norm (raw (n+2)))).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by push_cast; have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n; linarith))
  have hs := hg.summable.of_nonneg_of_le (fun n => abs_nonneg _) hle
  have h₁ := hasSum_head (f := fun n => f (n+1)) hs.hasSum
  have h₀ := hasSum_head (f := f) h₁
  have hc : 0 ≤ 4/Real.pi := by positivity
  have hv := hasSum_head (f := fun n => |centerV n|) (y := (4/Real.pi)*(f 0+(f 1+∑' n, f (n+2)))) (by
    have he (n : ℕ) : |centerV (n+1)| = (4/Real.pi) * f n := by
      simp [centerV, f, mul_div_assoc, abs_mul, abs_of_nonneg hc]
    simpa only [he] using h₀.mul_left (4/Real.pi))
  refine ⟨?_, ?_, centerV_eval⟩
  · simpa using hv.summable
  · simp only [one_pow,mul_one]
    rw [hv.tsum_eq]
    have hb := hs.tsum_le_tsum hle hg.summable
    rw [hg.tsum_eq] at hb
    have h0 : f 0 = 1/2 := by norm_num [f,A]
    have h1 : f 1 = 1/4 := by norm_num [f,A]
    rw [h0,h1]
    simp only [centerV, abs_zero, zero_add]
    apply (mul_le_mul_of_nonneg_left (show (1/2:ℝ)+(1/4+∑' n, f (n+2)) ≤ 21/16 by linarith) hc).trans
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ Real.pi_pos).2
    nlinarith [Real.pi_gt_d2]
    
#print axioms centerV_rep
#print axioms centerL_rep

end A344388.HighMoment
end

-- HighGauss.lean
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace A344388.HighMoment

private theorem pow_integrable (n : ℕ) :
    Integrable (fun z : ℝ => z ^ n) (gaussianReal 0 1) := by
  have hm : MemLp id (n : ℝ≥0∞) (gaussianReal 0 1) := by
    rw [← ENNReal.coe_natCast]
    exact memLp_id_gaussianReal (μ := 0) (v := 1) (n : ℝ≥0)
  apply Integrable.mono' hm.integrable_norm_pow' (by fun_prop)
  filter_upwards with z
  simp [Real.norm_eq_abs]

private theorem monomial_integrable (c u : ℝ) (n : ℕ) :
    Integrable (fun z : ℝ => c * (u * z) ^ n) (gaussianReal 0 1) := by
  simpa only [mul_pow, mul_assoc] using (pow_integrable n).const_mul (c * u ^ n)

private theorem integral_monomial (c u : ℝ) (n : ℕ) :
    (∫ z : ℝ, c * (u * z) ^ n ∂gaussianReal 0 1) = c * GaussMoment.mom n * u ^ n := by
  simp only [mul_pow, ← mul_assoc, integral_const_mul, GaussMoment.mom]
  ring

private theorem polynomial_integrable (k : ℕ → ℝ) (u : ℝ) :
    Integrable (fun z : ℝ => ∑ n ∈ Finset.range 48, k n * (u * z) ^ n)
      (gaussianReal 0 1) :=
  integrable_finsetSum _ (fun n _ => monomial_integrable (k n) u n)

private theorem integral_polynomial (k : ℕ → ℝ) (u : ℝ) :
    (∫ z : ℝ, (∑ n ∈ Finset.range 48, k n * (u * z) ^ n) ∂gaussianReal 0 1) =
      ∑ n ∈ Finset.range 48, k n * GaussMoment.mom n * u ^ n := by
  rw [integral_finsetSum _ (fun n _ => monomial_integrable (k n) u n)]
  simp only [integral_monomial]

private theorem mom_even_succ (n : ℕ) :
    GaussMoment.mom (2 * n + 2) = (Nat.doubleFactorial (2 * n + 1) : ℝ) := by
  induction n with
  | zero => simpa [GaussMoment.mom_zero] using GaussMoment.mom_rec 0
  | succ n ih =>
      rw [show 2 * (n + 1) + 2 = (2 * n + 2) + 2 by omega, GaussMoment.mom_rec, ih,
        show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, Nat.doubleFactorial_add_two]
      push_cast <;> ring

private theorem mom_48 : GaussMoment.mom 48 = 1192568192774434123539907640625 := by
  rw [show (48 : ℕ) = 2 * 23 + 2 by decide, mom_even_succ]
  norm_num [Nat.doubleFactorial]

/-- The integrated error of the degree-47 approximation on the high chart. -/
theorem gaussian_error_48 {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1 / 16) :
    (∫ z : ℝ, (10 : ℝ) ^ 18 * (u * z) ^ 48 ∂gaussianReal 0 1) < 1 / 4000000000 := by
  rw [integral_monomial, mom_48]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hu' 48)
    (by positivity)) ?_
  norm_num

/-- A continuous function with the given polynomial error is Gaussian integrable at every scale. -/
theorem gaussian_transfer_integrable (f : ℝ → ℝ) (hf : Continuous f) (k : ℕ → ℝ)
    (h : ∀ w : ℝ, |f w - ∑ n ∈ Finset.range 48, k n * w ^ n| ≤ (10 : ℝ) ^ 18 * w ^ 48)
    (u : ℝ) :
    Integrable (fun z : ℝ => f (u * z)) (gaussianReal 0 1) := by
  let p (z : ℝ) := ∑ n ∈ Finset.range 48, k n * (u * z) ^ n
  have hp : Continuous p := continuous_finsetSum _ (fun _ _ => by fun_prop)
  have hfu : Continuous (fun z : ℝ => f (u * z)) := hf.comp (by fun_prop)
  have he : Integrable (fun z : ℝ => f (u * z) - p z) (gaussianReal 0 1) := by
    apply (monomial_integrable ((10 : ℝ) ^ 18) u 48).mono' (hfu.sub hp).aestronglyMeasurable
    exact ae_of_all _ fun z => by
      change ‖f (u * z) - p z‖ ≤ (10 : ℝ) ^ 18 * (u * z) ^ 48
      simpa only [Real.norm_eq_abs, p] using h (u * z)
  have hpoly : Integrable p (gaussianReal 0 1) := polynomial_integrable k u
  have hsum := he.add hpoly
  change Integrable (fun z => (f (u * z) - p z) + p z) (gaussianReal 0 1) at hsum
  simpa only [sub_add_cancel] using hsum

/-- Integrate the polynomial approximation and its error envelope against the standard Gaussian. -/
theorem gaussian_transfer (f : ℝ → ℝ) (hf : Continuous f) (k : ℕ → ℝ)
    (h : ∀ w : ℝ, |f w - ∑ n ∈ Finset.range 48, k n * w ^ n| ≤ (10 : ℝ) ^ 18 * w ^ 48)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1 / 16) :
    (∫ z : ℝ, f (u * z) ∂gaussianReal 0 1) ≤
      (∑ n ∈ Finset.range 48, k n * GaussMoment.mom n * u ^ n) + 1 / 4000000000 := by
  let p (z : ℝ) := ∑ n ∈ Finset.range 48, k n * (u * z) ^ n
  let e (z : ℝ) := (10 : ℝ) ^ 18 * (u * z) ^ 48
  have hp : Integrable p (gaussianReal 0 1) := polynomial_integrable k u
  have he : Integrable e (gaussianReal 0 1) := monomial_integrable _ u 48
  calc
    (∫ z : ℝ, f (u * z) ∂gaussianReal 0 1) ≤ ∫ z : ℝ, p z + e z ∂gaussianReal 0 1 := by
      refine integral_mono (gaussian_transfer_integrable f hf k h u) (hp.add he) (fun z => ?_)
      exact sub_le_iff_le_add'.mp ((le_abs_self (f (u * z) - p z)).trans (h (u * z)))
    _ = (∑ n ∈ Finset.range 48, k n * GaussMoment.mom n * u ^ n) +
        (∫ z : ℝ, e z ∂gaussianReal 0 1) := by
      rw [integral_add hp he, integral_polynomial k u]
    _ ≤ _ := by
      gcongr
      exact (gaussian_error_48 hu hu').le

#print axioms gaussian_error_48
#print axioms gaussian_transfer_integrable
#print axioms gaussian_transfer

end A344388.HighMoment
end

-- HighChart.lean
section
/-! Uniform high-chart bound for the A344388 witness, including both endpoints. -/
namespace A344388.HighMoment
open ProbabilityTheory MeasureTheory Real Finset

/-- The complex representation agrees with the actual witness on the entire central segment. -/
theorem highK_center {w : ℝ} (hw : |w| ≤ 1) :
    (highK (1+w) : ℂ) = expandLogQuad (w : ℂ) +
      (HrBound.poly (centerCheb (w : ℂ)).re HrBound.coeffs : ℂ) := by
  have hw' : 0 ≤ 1+w := by linarith [(abs_le.mp hw).1]
  rw [centerCheb_real hw, expandLogQuad_real hw, Complex.ofReal_re, highK,
    abs_of_nonneg (arctan_nonneg.mpr hw'), HrBound.hr, Complex.ofReal_add]

theorem high_integrable (u : ℝ) :
    Integrable (fun z : ℝ => highK (1+u*z)) (gaussianReal 0 1) := by
  exact gaussian_transfer_integrable (fun w => highK (1+w))
    (continuous_highK.comp (continuous_const.add continuous_id)) Finite.km
    (global_error centerV_rep centerL_rep) u

theorem high_chart_sharp {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/16) :
    (∫ z : ℝ, highK (1+u*z) ∂gaussianReal 0 1) - baseline u ≤
      558826405 / 10000000000 := by
  have hg := gaussian_transfer (fun w => highK (1+w))
    (continuous_highK.comp (continuous_const.add continuous_id)) Finite.km
    (global_error centerV_rep centerL_rep) hu hu'
  have hb : |baseline u - ∑ n ∈ range 48, Finite.bm n * u^n| ≤ 1/4000000000 :=
    baseline_error baseV_rep baseL_rep hu hu'
  have hp := Finite.bound_of_check Finite.checked hu hu'
  linarith only [hg, (abs_le.mp hb).1, hp]

/-- The common upper bound requested by the outer chart assembly. -/
theorem high_chart_upper {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/16) :
    (∫ z : ℝ, highK (1+u*z) ∂gaussianReal 0 1) -
      log (√(1+u^2)) - HrBound.hr (π/2 - arctan u) ≤ 0.05588264530844 := by
  have h := high_chart_sharp hu hu'
  unfold baseline at h
  linarith only [h]

/-- Equivalent formulation with real logarithms and the even angular witness. -/
theorem high_chart_explicit {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/16) :
    (∫ z : ℝ, (log (1+(1+u*z)^2)/2 + HrBound.witness (arctan (1+u*z)))
      ∂gaussianReal 0 1) - log (1+u^2)/2 - HrBound.hr (π/2 - arctan u)
        ≤ 0.05588264530844 := by
  have he (x : ℝ) : highK x = log (1+x^2)/2 + HrBound.witness (arctan x) := by
    rw [highK, log_sqrt (by positivity)]
    rfl
  have h := high_chart_upper hu hu'
  simp only [he, log_sqrt (by positivity : 0 ≤ 1+u^2)] at h
  exact h

#print axioms highK_center
#print axioms high_integrable
#print axioms high_chart_sharp
#print axioms high_chart_upper
#print axioms high_chart_explicit

end A344388.HighMoment
end
end

namespace OMA.S_oeis_a344388
open A344388.HrBound MeasureTheory ProbabilityTheory Set

theorem low_bound_suffices
    (hMid : ∀ s ∈ Icc (-31:ℝ) (Real.log 16),
      (∫ v : ℝ, lowJoined witness s v) -
        Real.log (Real.sqrt (1+(Real.exp s)^2)) -
        witness (Real.arctan (Real.exp s)) ≤ 5588262330844/100000000000000 + 24/1000000000) :
    ¬ (type_of% @OMA.S_oeis_a344388.main) := by
  apply refute_from_native_high_and_low _ hMid
  intro u hu hu'
  exact A344388.HighMoment.high_chart_explicit hu hu'

#print axioms low_bound_suffices
end OMA.S_oeis_a344388
namespace OMA
theorem disproof : ¬ (type_of% @OMA.S_oeis_a344388.main) := by
  apply S_oeis_a344388.low_bound_suffices
  intro s hs
  exact LowContour.verifiedLowMid s hs
#print axioms disproof
end OMA
