import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace A344388.InnerGauss
open Real
lemma double_lower (t c:ℝ) (hc:0≤c) (h:c≤cos t) : 2*c^2-1 ≤ cos (2*t) :=by
 rw[cos_two_mul]
 nlinarith [mul_self_le_mul_self hc h]
theorem coarse_angle (θ:ℝ)(h:|θ|≤7/10):1/6≤cos (2*θ):=by
 have h1 : θ/4 * (θ/4) ≤ (7/40)^2 := by
  have h': |θ/4|≤7/40 :=by rw[abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)];linarith
  nlinarith [sq_abs (θ/4),mul_self_le_mul_self (abs_nonneg (θ/4)) h']
 have a: (98468:ℝ)/100000≤cos (θ/4):=by nlinarith [one_sub_sq_div_two_le_cos (x:=θ/4)]
 have b: (93918:ℝ)/100000≤cos (θ/2):=by
  have z:=double_lower (θ/4) (98468/100000) (by norm_num) a
  rw[show 2*(θ/4)=θ/2 by ring] at z
  linarith
 have c: (76410:ℝ)/100000≤cos θ:=by
  have z:=double_lower (θ/2) (93918/100000) (by norm_num) b
  rw[show 2*(θ/2)=θ by ring] at z
  linarith
 have z:=double_lower θ (76410/100000) (by norm_num) c
 linarith

-- Bound a *single shifted Gaussian*.  H is the real part of its complex exponent.
theorem coarse_damped {t H:ℝ}(ht:0≤t) (hH:H≤ -t^2/12+t/32):
 t*exp H ≤ 512/253 :=by
 have sep:H≤3/256-t^2/16:=by nlinarith [sq_nonneg (t-3/4)]
 have e: exp H ≤ exp (3/256) * exp (-(t^2/16)) :=by
  rw[←exp_add];apply exp_le_exp.mpr;linarith
 have small : exp (3/256) ≤ 256/253 :=by
  exact (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans_eq (by norm_num)
 have dec : t*exp (-(t^2/16))≤2 :=by
  rw[exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  nlinarith [add_one_le_exp (t^2/16),sq_nonneg (t-4)]
 calc
  t*exp H ≤ t*(exp (3/256)*exp (-(t^2/16))) :=mul_le_mul_of_nonneg_left e ht
  _= exp (3/256)*(t*exp (-(t^2/16))) :=by ring
  _≤ (256/253)*2 :=mul_le_mul small dec (mul_nonneg ht (exp_pos _).le) (by norm_num)
  _=512/253 :=by norm_num

theorem coarse_shift {a b r t:ℝ}(ht:0≤t)(ha:|a|≤t)(hr:|r|≤1/32)(hD:t^2/6≤a^2-b^2):
 t*exp ((b^2-(a-r)^2)/2)≤512/253:=by
 apply coarse_damped ht
 have ab:a*r≤t*(1/32):=calc
  a*r ≤ |a*r|:=le_abs_self _
  _=|a| * |r|:=abs_mul _ _
  _≤t*(1/32):=mul_le_mul ha hr (abs_nonneg r) ht
 nlinarith[sq_nonneg r]

theorem fine_shift {a b r:ℝ}(hD:0<a^2-b^2)(hB:23*b^2≤a^2-b^2)(hr:r^2≤328):
 (b^2-(a-r)^2)/2 ≤ 8:=by
 have H:(a^2-b^2)*(b^2-(a-r)^2)=r^2*b^2-(a^2-b^2-r*a)^2:=by ring
 have p:r^2*b^2≤328*b^2:=mul_le_mul_of_nonneg_right hr (sq_nonneg b)
 have hh:(a^2-b^2)*(b^2-(a-r)^2)≤(a^2-b^2)*16:=by nlinarith[sq_nonneg (a^2-b^2-r*a)]
 have k:= (mul_le_mul_iff_right₀ hD).mp hh
 linarith
#print axioms coarse_angle
#print axioms coarse_shift
#print axioms fine_shift
end A344388.InnerGauss
