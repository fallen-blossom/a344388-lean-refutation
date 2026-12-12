import FinePoisson
import Mathlib.Analysis.Calculus.Deriv.MeanValue
namespace A344388.Poisson
open Real Set
noncomputable def pm (k:ℕ)(m:ℝ):ℝ:= exp (-m)*(m^k/k.factorial)
theorem pm_eq (x:ℝ)(k:ℕ):pm k (x^2/2)=prob x k:=rfl
lemma pm_deriv (k:ℕ)(x:ℝ):HasDerivAt (pm (k+1))
  (exp (-x)*x^k*((k:ℝ)+1-x)/(k+1).factorial) x:=by
  have a:= (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
  have b:=((hasDerivAt_pow (k+1) x).div_const (((k+1).factorial):ℝ))
  have c : HasDerivAt (pm (k+1)) _ x:=a.mul b
  convert c using 1
  simp only [Function.comp_apply,id_eq,Nat.cast_succ,Nat.add_sub_cancel,Nat.succ_sub_one,pow_succ]
  ring
theorem pm_up (k:ℕ):MonotoneOn (pm (k+1)) (Icc 0 (k+1:ℝ)):=by
  have dd: Differentiable ℝ (pm (k+1)):=fun x=>(pm_deriv k x).differentiableAt
  apply monotoneOn_of_deriv_nonneg (convex_Icc ..) dd.continuous.continuousOn dd.differentiableOn
  intro x hx
  have h:=interior_subset hx
  rw [(pm_deriv k x).deriv]
  exact div_nonneg (mul_nonneg (mul_nonneg (exp_pos _).le (pow_nonneg h.1 _)) (sub_nonneg.mpr h.2)) (by positivity)
theorem pm_down (k:ℕ):AntitoneOn (pm (k+1)) (Ici (k+1:ℝ)):=by
  have dd: Differentiable ℝ (pm (k+1)):=fun x=>(pm_deriv k x).differentiableAt
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) dd.continuous.continuousOn dd.differentiableOn
  intro x hx
  have h: (k:ℝ)+1≤x:=interior_subset hx
  rw [(pm_deriv k x).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (exp_pos _).le (pow_nonneg (by linarith : 0≤x) _)) (sub_nonpos.mpr h)) (by positivity)
theorem pm_zero_down : Antitone (pm 0):=by
 intro x y h;simpa [pm] using exp_le_exp.mpr (neg_le_neg h)
theorem sparse (k:ℕ)(m a b eps:ℝ)(hm:0≤m)(ha:0≤a)(hl:a≤(k:ℝ)+1)(hu:(k:ℝ)+1≤b)
 (hlc:pm (k+1) a≤eps)(hrc:pm (k+1) b≤eps)(outside:m≤a ∨ b≤m): pm (k+1) m≤eps:=by
  rcases outside with l|r
  · exact ((pm_up k) ⟨hm,l.trans hl⟩ ⟨ha,hl⟩ l).trans hlc
  · exact ((pm_down k) hu (hu.trans r) r).trans hrc
#print axioms sparse
end A344388.Poisson
