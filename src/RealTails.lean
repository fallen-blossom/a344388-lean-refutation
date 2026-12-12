import RealBridge
import FXRectCap
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set Complex
open scoped Interval Topology
namespace LowContour
open A344388.High

theorem cRun_as_cl (x:ℂ) (cs:List ℤ) : cRun x (calcCoeffs cs) = cl x cs := by
  induction cs with
  | nil => rfl
  | cons k ks ih =>
    change cRun x (((k:ℂ)/((10^16:ℕ):ℂ)) :: calcCoeffs ks) = cl x (k::ks)
    simp only [cRun,cl,ih]
    push_cast
    norm_num

theorem hr_realBound_half {t:ℝ} (h0:0≤t) (h1:t≤Real.pi/2) : |hr t|≤1/2 := by
  let z : ℝ := 4*t/Real.pi-1
  have hz : |z|≤1 := by
    rw [abs_le]
    dsimp [z]
    constructor
    · simpa using (sub_le_sub_right (div_nonneg (by positivity : 0 ≤ 4*t) Real.pi_pos.le) 1)
    · rw [sub_le_iff_le_add, div_le_iff₀ Real.pi_pos]
      nlinarith
  have q := A344388.QStrip.rect4 (z:ℂ) (by simpa using hz) (by norm_num)
  have eq : (hr t:ℂ) = poly (z:ℂ) coeffs := by
    rw [← complexWitness_ofReal]
    unfold complexWitness cLiftWitness
    dsimp [z]
    rw [show (4*(t:ℂ)/(Real.pi:ℂ)-1) = ((4*t/Real.pi-1:ℝ):ℂ) by push_cast; rfl]
    rw [show kernelCoeffs=coeffs from rfl,cRun_as_cl]
    rfl
  rw [←eq, Complex.norm_real, Real.norm_eq_abs] at q
  norm_num at q ⊢
  exact q

theorem hr_arctanRatio_bound {u m : ℝ} (hu : 0 ≤ u) (hm : 0 < m) :
    |hr (Real.arctan (u/m))| ≤ 1 := by
  refine (hr_realBound_half ?_ (Real.arctan_lt_pi_div_two _).le).trans (by norm_num)
  exact Real.arctan_nonneg.mpr (div_nonneg hu hm.le)

theorem normG_nonneg : 0 ≤ normG := by
  unfold normG
  positivity
theorem normG_le_one : normG ≤ 1 := by
  unfold normG
  have h : 1 ≤ Real.sqrt (2*Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [Real.pi_gt_three]
  rwa [div_le_iff₀ (lt_of_lt_of_le (by norm_num) h),one_mul]

theorem leftFold_bound {s u:ℝ} (hs₁ : -31 ≤ s) (hs₂ : s ≤ Real.log 16)
    (hu₁ : 0 ≤ u) (hu₂ : u ≤ Real.exp (-36)) :
    |realFold s u| ≤ 64 := by
  let m := Real.exp s
  have hm : 0 < m := Real.exp_pos s
  have hExp : m ≤ 16 := (Real.exp_le_exp.mpr hs₂).trans_eq (Real.exp_log (by norm_num))
  have hu : u ≤ 1 := hu₂.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hl : -31 ≤ Real.log (m^2+u^2)/2 := by
    have he : Real.exp (-62) ≤ m^2+u^2 := by
      have hn : Real.exp (-31) ≤ m := Real.exp_le_exp.mpr hs₁
      rw [show (-62:ℝ)= -31+ -31 by norm_num,Real.exp_add]
      nlinarith [pow_le_pow_left₀ (Real.exp_pos (-31)).le hn (2:ℕ),sq_nonneg u]
    have hh := Real.log_le_log (Real.exp_pos _) he
    rw [Real.log_exp] at hh
    linarith
  have hr' : Real.log (m^2+u^2)/2 ≤ 31 := by
    have hpos : 0 < m^2+u^2 := by positivity
    have hh : Real.sqrt (m^2+u^2) ≤ 17 := by
      rw [Real.sqrt_le_iff]
      constructor
      · norm_num
      · nlinarith [pow_le_pow_left₀ hm.le hExp (2:ℕ),pow_le_pow_left₀ hu₁ hu (2:ℕ)]
    have H := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hpos)
    rw [Real.log_sqrt hpos.le] at H
    linarith
  have ha : |Real.log (m^2+u^2)/2+hr (Real.arctan (u/m))| ≤ 32 :=
    (abs_add_le ..).trans ((add_le_add (abs_le.mpr ⟨hl,hr'⟩) (hr_arctanRatio_bound hu₁ hm)).trans (by norm_num))
  have hg (x:ℝ) : Real.exp (-x^2/2) ≤ 1 := by
    apply Real.exp_le_one_iff.2
    nlinarith [sq_nonneg x]
  change |normG*(Real.exp (-(u-m)^2/2)+Real.exp (-(u+m)^2/2))*
    (Real.log (m^2+u^2)/2+hr (Real.arctan (u/m)))| ≤ _
  rw [abs_mul, abs_of_nonneg (mul_nonneg normG_nonneg (by positivity))]
  have H : normG*(Real.exp (-(u-m)^2/2)+Real.exp (-(u+m)^2/2)) ≤ 2 := by
    calc _ ≤ 1 * (Real.exp (-(u-m)^2/2)+Real.exp (-(u+m)^2/2)) :=
          mul_le_mul_of_nonneg_right normG_le_one (by positivity)
         _ ≤ _ := by linarith [hg (u-m), hg (u+m)]
  exact (mul_le_mul H ha (abs_nonneg _) (by norm_num)).trans (by norm_num)

end LowContour
#print axioms LowContour.leftFold_bound

namespace LowContour
open A344388.High

theorem rightFold_bound {s u : ℝ} (hs : s ≤ Real.log 16) (hu : 33 ≤ u) :
    |realFold s u| ≤ Real.exp (-u) := by
  let m := Real.exp s
  have hm : 0 < m := Real.exp_pos s
  have hM : m ≤ 16 := (Real.exp_le_exp.mpr hs).trans_eq (Real.exp_log (by norm_num))
  have hu0 : 0 ≤ u := by linarith
  have e0 : u / 2 ≤ u-m := by linarith
  have e1 : u / 2 ≤ u+m := by linarith
  have hsq : 2*u ≤ (u/2)^2/2 := by nlinarith [mul_nonneg hu0 (show 0 ≤ u-16 by linarith)]
  have g0 : Real.exp (-(u-m)^2/2) ≤ Real.exp (-(2*u)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [pow_le_pow_left₀ (show 0 ≤ u/2 by linarith) e0 (2:ℕ)]
  have g1 : Real.exp (-(u+m)^2/2) ≤ Real.exp (-(2*u)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [pow_le_pow_left₀ (show 0 ≤ u/2 by linarith) e1 (2:ℕ)]
  let t := Real.sqrt (m^2+u^2)
  have ht0 : 0 < t := Real.sqrt_pos.2 (by positivity)
  have ht1 : 1 ≤ t := by
    dsimp [t]
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ u-1 by linarith) (show 0 ≤ u+1 by linarith)]
  have ht2 : t ≤ 2*u := by
    dsimp [t]
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith [pow_le_pow_left₀ hm.le (hM.trans (by linarith : (16:ℝ) ≤ u)) (2:ℕ)]
  have hLog : |Real.log (m^2+u^2)/2| ≤ 2*u := by
    rw [←Real.log_sqrt (by positivity : 0≤m^2+u^2)]
    change |Real.log t| ≤ _
    rw [abs_of_nonneg (Real.log_nonneg ht1)]
    linarith [Real.log_le_sub_one_of_pos ht0]
  have hA : |Real.log (m^2+u^2)/2+hr (Real.arctan (u/m))| ≤ 2*u+1 :=
    (abs_add_le ..).trans (add_le_add hLog (hr_arctanRatio_bound hu0 hm))
  have hSum : normG*(Real.exp (-(u-m)^2/2)+Real.exp (-(u+m)^2/2)) ≤
      2*Real.exp (-(2*u)) := by
    calc _ ≤ 1*(Real.exp (-(u-m)^2/2)+Real.exp (-(u+m)^2/2)) :=
          mul_le_mul_of_nonneg_right normG_le_one (by positivity)
         _ ≤ _ := by linarith
  have hx : 2*(2*u+1) ≤ Real.exp u := by
    have k := Real.sum_le_exp_of_nonneg hu0 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at k
    nlinarith [mul_nonneg hu0 (show 0 ≤ u-32 by linarith)]
  change |normG*(Real.exp (-(u-m)^2/2)+Real.exp (-(u+m)^2/2))*
    (Real.log (m^2+u^2)/2+hr (Real.arctan (u/m)))| ≤ _
  rw [abs_mul, abs_of_nonneg (mul_nonneg normG_nonneg (by positivity))]
  calc _ ≤ 2*Real.exp (-(2*u))*(2*u+1) := mul_le_mul hSum hA (abs_nonneg _) (by positivity)
       _ = Real.exp (-(2*u))*(2*(2*u+1)) := by ring
       _ ≤ Real.exp (-(2*u))*Real.exp u := mul_le_mul_of_nonneg_left hx (by positivity)
       _ = _ := by rw [←Real.exp_add]; congr 1; ring
end LowContour
#print axioms LowContour.rightFold_bound

namespace LowContour
open A344388.High

theorem exp_cutoff_bounds :
    33 ≤ Real.exp (7/2) ∧ Real.exp (7/2) ≤ 34 := by
  have l := Real.sum_le_exp_of_nonneg (x:=(7/8:ℝ)) (by norm_num) 10
  have u := Real.exp_bound' (x:=(7/8:ℝ)) (by norm_num) (by norm_num) (n:=10) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at l u
  have hL : (1199/500:ℝ) ≤ Real.exp (7/8) := by linarith
  have hU : Real.exp (7/8) ≤ (12/5:ℝ) := by linarith
  rw [show (7/2:ℝ)= (4:ℕ)*(7/8:ℝ) by norm_num, Real.exp_nat_mul]
  constructor
  · exact (show (33:ℝ) ≤ (1199/500)^4 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) hL _)
  · exact (pow_le_pow_left₀ (by positivity) hU 4).trans (by norm_num)

theorem exp_neg_integer_small (n : ℕ) : Real.exp (-(n:ℝ)) ≤ (2/5:ℝ)^n := by
  have a := Real.sum_le_exp_of_nonneg (x:=(1:ℝ)) (by norm_num) 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at a
  have z : Real.exp (-1) ≤ 2/5 := by
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    linarith
  rw [show -(n:ℝ)=(n:ℝ)*(-1) by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) z n

theorem leftFold_integral {s : ℝ} (hs₁ : -31 ≤ s) (hs₂ : s ≤ Real.log 16) :
    |∫ u in Ioc 0 (Real.exp (-36)), realFold s u| ≤ 64*Real.exp (-36) := by
  have hs : volume (Ioc (0:ℝ) (Real.exp (-36))) < ⊤ := by rw [Real.volume_Ioc]; simp
  have h := norm_setIntegral_le_of_norm_le_const (μ:=volume) (f:=realFold s) (C:=64) hs
    (fun u hu => by
      rw [Real.norm_eq_abs]
      exact leftFold_bound hs₁ hs₂ hu.1.le hu.2)
  rw [Real.volume_real_Ioc_of_le (Real.exp_pos _).le,sub_zero,Real.norm_eq_abs] at h
  simpa [mul_comm] using h

theorem rightFold_integral {s : ℝ} (hs : s ≤ Real.log 16) :
    |∫ u in Ioi (Real.exp (7/2)), realFold s u| ≤ Real.exp (-33) := by
  let b := Real.exp (7/2)
  have hExp : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi b) := integrableOn_exp_neg_Ioi b
  have hreal : IntegrableOn (realFold s) (Ioi b) := by
    refine hExp.mono' (realFold_continuous s).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs]
    exact rightFold_bound hs (exp_cutoff_bounds.1.trans hu.le)
  have hmono := setIntegral_mono_on hreal.norm hExp measurableSet_Ioi (fun u hu => by
    rw [Real.norm_eq_abs]
    exact rightFold_bound hs (exp_cutoff_bounds.1.trans hu.le))
  rw [integral_exp_neg_Ioi] at hmono
  have hk := (norm_integral_le_integral_norm (μ:=volume.restrict (Ioi b)) (realFold s)).trans hmono
  rw [Real.norm_eq_abs] at hk
  exact hk.trans (Real.exp_le_exp.mpr (neg_le_neg exp_cutoff_bounds.1))

theorem exactTailBudget :
    64*Real.exp (-36) + Real.exp (-33) < 1/10^10 := by
  have h := add_le_add (mul_le_mul_of_nonneg_left (exp_neg_integer_small 36) (by norm_num : (0:ℝ) ≤ 64))
      (exp_neg_integer_small 33)
  exact h.trans_lt (by norm_num)

end LowContour
#print axioms LowContour.leftFold_integral
#print axioms LowContour.rightFold_integral
#print axioms LowContour.exactTailBudget

namespace LowContour
open A344388.High

theorem positiveFold_tailIoi {s : ℝ} (hLo : -31 ≤ s) (hHi : s ≤ Real.log 16) :
    |(∫ u in Ioi (0:ℝ), realFold s u) -
      ∫ u in Real.exp (-36)..Real.exp (7/2), realFold s u| < 1/10^10 := by
  let a := Real.exp (-36)
  let b := Real.exp (7/2)
  let f := realFold s
  have h0 : 0 ≤ a := (Real.exp_pos _).le
  have hab : a ≤ b := Real.exp_le_exp.mpr (by norm_num)
  have hA : IntegrableOn f (Ioc 0 a) := (intervalIntegrable_iff_integrableOn_Ioc_of_le h0).mp
    ((realFold_continuous s).intervalIntegrable 0 a)
  have hB : IntegrableOn f (Ioc a b) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
    ((realFold_continuous s).intervalIntegrable a b)
  have hExp : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi b) := integrableOn_exp_neg_Ioi b
  have hC : IntegrableOn f (Ioi b) := by
    refine hExp.mono' (realFold_continuous s).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs]
    exact rightFold_bound hHi (exp_cutoff_bounds.1.trans hu.le)
  have h1 : Disjoint (Ioc 0 a) (Ioc a b) := by
    apply Set.disjoint_left.mpr
    intro x hx hxx
    exact (not_lt_of_ge hx.2) hxx.1
  have h2 : Disjoint (Ioc 0 b) (Ioi b) := by
    apply Set.disjoint_left.mpr
    intro x hx hxx
    exact (not_lt_of_ge hx.2) hxx
  have k := setIntegral_union h1 measurableSet_Ioc hA hB
  rw [Ioc_union_Ioc_eq_Ioc h0 hab] at k
  have hAB : IntegrableOn f (Ioc 0 b) := by
    rw [←Ioc_union_Ioc_eq_Ioc h0 hab]
    exact hA.union hB
  have k2 := setIntegral_union h2 measurableSet_Ioi hAB hC
  rw [Ioc_union_Ioi_eq_Ioi (h0.trans hab),k] at k2
  change |(∫ u in Ioi (0:ℝ), f u) - ∫ u in a..b, f u| < _
  rw [k2, intervalIntegral.integral_of_le hab]
  have e : ((∫ u in Ioc 0 a, f u)+(∫ u in Ioc a b, f u)+(∫ u in Ioi b, f u))-
      (∫ u in Ioc a b, f u) = (∫ u in Ioc 0 a, f u)+(∫ u in Ioi b, f u) := by ring
  rw [e]
  exact ((abs_add_le ..).trans
    (add_le_add (leftFold_integral hLo hHi) (rightFold_integral hHi))).trans_lt exactTailBudget

theorem positiveFold_full_realData (s : ℝ) :
    (∫ u in Ioi (0:ℝ), realFold s u) = ∫ v : ℝ, A344388.Low.realData s normG v := by
  have he : Real.exp '' (univ : Set ℝ) = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨y,_,rfl⟩
      exact Real.exp_pos _
    · intro hx
      exact ⟨Real.log x, trivial, Real.exp_log hx⟩
  have hi := integral_image_eq_integral_abs_deriv_smul (s := (univ : Set ℝ)) MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn (realFold s)
  rw [he] at hi
  simp only [Measure.restrict_univ, abs_of_pos (Real.exp_pos _), smul_eq_mul] at hi
  rw [hi]
  apply integral_congr_ae
  filter_upwards with v
  rw [realData_eq_fold,mul_comm]

theorem lowGlobalWithTail (B : ℝ)
    (hB : |B| ≤ 1)
    (hc : ∀ p : ℕ, p < 893 →
      |(∫ v in (-36:ℝ)..(7/2), A344388.Low.realData ((-4024:ℝ)/128+(p:ℝ)/32) normG v) -
       Kreal hr (Real.exp ((-4024:ℝ)/128+(p:ℝ)/32)) - B| ≤ 53/10^10)
    (hf : ∀ p : ℕ, p < 897 →
      |(∫ v in (-36:ℝ)..(7/2), A344388.Low.realData ((-526:ℝ)/128+(p:ℝ)/128) normG v) -
       Kreal hr (Real.exp ((-526:ℝ)/128+(p:ℝ)/128)) - B| ≤ 53/10^10)
    {s : ℝ} (hs : s ∈ Icc (-31:ℝ) (Real.log 16)) :
    |(∫ v : ℝ, A344388.Low.realData s normG v) - Kreal hr (Real.exp s) - B| < 23/10^9 := by
  have h0 : ‖(B:ℂ)‖ ≤ 1 := by simpa only [norm_real,Real.norm_eq_abs] using hB
  have hM := allTruncatedFromGrid (B:=(B:ℂ)) (a:=Real.exp (-36)) (b:=Real.exp (7/2))
    (Real.exp_pos _) (Real.exp_le_exp.mpr (by norm_num)) exp_cutoff_bounds.2 h0
    (fun p hp => by rw [complexResidual_real,norm_real,Real.norm_eq_abs]; exact hc p hp)
    (fun p hp => by rw [complexResidual_real,norm_real,Real.norm_eq_abs]; exact hf p hp) hs
  rw [complexResidual_real,norm_real,Real.norm_eq_abs] at hM
  have ht := positiveFold_tailIoi hs.1 hs.2
  rw [positiveFold_full_realData,integral_change_to_realData] at ht
  have h := abs_add_le
    ((∫ v : ℝ, A344388.Low.realData s normG v) - ∫ v in (-36:ℝ)..(7/2), A344388.Low.realData s normG v)
    ((∫ v in (-36:ℝ)..(7/2), A344388.Low.realData s normG v) - Kreal hr (Real.exp s) - B)
  have eq : ((∫ v : ℝ, A344388.Low.realData s normG v) -
           ∫ v in (-36:ℝ)..(7/2), A344388.Low.realData s normG v) +
      ((∫ v in (-36:ℝ)..(7/2), A344388.Low.realData s normG v) -
         Kreal hr (Real.exp s) - B) =
    (∫ v : ℝ, A344388.Low.realData s normG v) - Kreal hr (Real.exp s) - B := by ring
  rw [eq] at h
  linarith
end LowContour
#print axioms LowContour.lowGlobalWithTail
