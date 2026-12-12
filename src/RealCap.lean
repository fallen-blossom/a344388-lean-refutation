import Analytic818
namespace A344388.HrBound
open Real Set

private theorem abs_sin_natmul (n : ℕ) (x : ℝ) :
    |sin ((n:ℝ)*x)| ≤ n*|sin x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,sin_add]
    calc
      _ ≤ |sin ((n:ℝ)*x)*cos x|+|cos ((n:ℝ)*x)*sin x| := abs_add_le ..
      _ ≤ (n:ℝ)*|sin x|+|sin x| := by
        rw [abs_mul,abs_mul]
        exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ih)
          (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))
      _ = _ := by ring

private theorem cos_diff (x y : ℝ) :
    cos x-cos y = -2*sin ((x+y)/2)*sin ((x-y)/2) := by
  let a := (x+y)/2
  let b := (x-y)/2
  have hx : x=a+b := by dsimp [a,b]; ring
  have hy : y=a-b := by dsimp [a,b]; ring
  change cos x - cos y = -2*sin a*sin b
  rw [hx,hy,cos_add,cos_sub]
  ring

private theorem abs_cos_mul_diff (n : ℕ) (x y : ℝ) :
    |cos ((n:ℝ)*x)-cos ((n:ℝ)*y)| ≤ (n:ℝ)^2*|cos x-cos y| := by
  rw [cos_diff ((n:ℝ)*x) ((n:ℝ)*y), cos_diff x y]
  have ha : ((n:ℝ)*x+(n:ℝ)*y)/2 = (n:ℝ)*((x+y)/2) := by ring
  have hb : ((n:ℝ)*x-(n:ℝ)*y)/2 = (n:ℝ)*((x-y)/2) := by ring
  rw [ha,hb]
  simp only [abs_mul,abs_neg,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
  calc
    _ ≤ (2*((n:ℝ)*|sin ((x+y)/2)|))*((n:ℝ)*|sin ((x-y)/2)|) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (abs_sin_natmul n _) (by norm_num))
        (abs_sin_natmul n _) (abs_nonneg _) (by positivity)
    _ = _ := by ring

noncomputable def cl (x : ℝ) : List ℤ → ℝ × ℝ
  | [] => (0,0)
  | k::ks => let (a,b) := cl x ks; ((k:ℝ)/10^16+2*x*a-b,a)

noncomputable def poly (x : ℝ) (ks : List ℤ) : ℝ := x*(cl x ks).1-(cl x ks).2

noncomputable def cs (θ : ℝ) (n : ℕ) : List ℤ → ℝ
  | [] => 0
  | k::ks => (k:ℝ)/10^16*cos ((n:ℝ)*θ)+cs θ (n+1) ks

private theorem cs_cl (θ : ℝ) (n : ℕ) (ks : List ℤ) :
    cs θ n ks =
      (cl (cos θ) ks).1*cos ((n:ℝ)*θ)-(cl (cos θ) ks).2*cos (((n:ℝ)-1)*θ) := by
  induction ks generalizing n with
  | nil => simp [cs,cl]
  | cons k ks ih =>
    rw [cs,ih]
    simp only [cl, Nat.cast_succ]
    change _ = ((k:ℝ)/10^16+2*cos θ*(cl (cos θ) ks).1-(cl (cos θ) ks).2)*cos ((n:ℝ)*θ) -
      (cl (cos θ) ks).1*cos (((n:ℝ)-1)*θ)
    have hs : ((n:ℝ)+1)*θ = (n:ℝ)*θ+θ := by ring
    have ht : ((n:ℝ)-1)*θ = (n:ℝ)*θ-θ := by ring
    have hu : ((n:ℝ)+1-1)*θ = (n:ℝ)*θ := by ring
    rw [hs,ht,hu,cos_add,cos_sub]
    ring

private theorem poly_on_cos (θ : ℝ) (ks : List ℤ) :
    poly (cos θ) ks=cs θ 1 ks := by
  simp [cs_cl,poly,mul_comm]

def weight (n : ℕ) : List ℤ → ℕ
  | [] => 0
  | k::ks => n^2*k.natAbs+weight (n+1) ks

theorem cs_difference (θ φ : ℝ) (n : ℕ) (ks : List ℤ) :
    |cs θ n ks-cs φ n ks| ≤ ((weight n ks:ℝ)/10^16)*|cos θ-cos φ| := by
  induction ks generalizing n with
  | nil => simp [cs,weight]
  | cons k ks ih =>
    simp only [cs,weight,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
    have he : (k:ℝ)/10^16*cos ((n:ℝ)*θ)+cs θ (n+1) ks -
        ((k:ℝ)/10^16*cos ((n:ℝ)*φ)+cs φ (n+1) ks) =
        (k:ℝ)/10^16*(cos ((n:ℝ)*θ)-cos ((n:ℝ)*φ))+
          (cs θ (n+1) ks-cs φ (n+1) ks) := by ring
    rw [he]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_div,abs_of_nonneg (show 0 ≤ (10:ℝ)^16 by positivity)]
    have h := mul_le_mul_of_nonneg_left (abs_cos_mul_diff n θ φ)
      (show 0 ≤ |(k:ℝ)|/10^16 by positivity)
    calc
      _ ≤ (|(k:ℝ)|/10^16)*((n:ℝ)^2*|cos θ-cos φ|)+
        ((weight (n+1) ks:ℝ)/10^16)*|cos θ-cos φ| := add_le_add h (ih _)
      _ = _ := by
        have heq : |(k:ℝ)| = k.natAbs := by rw [Nat.cast_natAbs,Int.cast_abs]
        rw [heq]
        ring

theorem poly_difference (x y : ℝ) (ks : List ℤ)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    |poly x ks-poly y ks| ≤ ((weight 1 ks:ℝ)/10^16)*|x-y| := by
  have h := cs_difference (arccos x) (arccos y) 1 ks
  rw [← poly_on_cos,← poly_on_cos,cos_arccos hx.1 hx.2,cos_arccos hy.1 hy.2] at h
  exact h

def coeffs : List ℤ := [3635410559798733,-282833330806564,-167543412442011,-72288829778350,-18925211664751,9829739542600,7879530184060,1659949088061,-1348413499549,-1321520227944,-391429108873,200853298927,283709618011,128782815275,-15699059792,-64680370667,-44805320969,-8702521822,12425354877,14477568414,6890859521,-622203938,-3805983158,-3168404415,-1096151716,527498999,1036718266,738247222,187749583,-185653370,-284908167,-187739416,-35072912,43794435,108080656,48897420]
noncomputable def hr (a : ℝ) : ℝ := poly (4*a/π-1) coeffs
theorem coeff_weight : weight 1 coeffs = 9198203813972057 := by decide +kernel

theorem hr_lipschitz (a b : ℝ) (ha : a ∈ Icc (0:ℝ) (π/2))
    (hb : b ∈ Icc (0:ℝ) (π/2)) : |hr a-hr b| ≤ 2*|a-b| := by
  have hp : 0 < π := Real.pi_pos
  have hScale (x : ℝ) (hx : x ∈ Icc (0:ℝ) (π/2)) : 4*x/π-1 ∈ Icc (-1:ℝ) 1 := by
    constructor
    · have h0 : 0 ≤ x := hx.1
      have h := div_nonneg (show 0 ≤ 4*x by positivity) hp.le
      linarith
    · have h1 : x ≤ π/2 := hx.2
      have h : 4*x/π ≤ 2 := (div_le_iff₀ hp).2 (by linarith)
      linarith
  have h := poly_difference _ _ coeffs (hScale a ha) (hScale b hb)
  rw [coeff_weight,show 4*a/π-1-(4*b/π-1)=(4/π)*(a-b) by ring, abs_mul,
    abs_of_nonneg (show 0 ≤ 4/π by positivity)] at h
  have hc : ((9198203813972057:ℝ)/10^16)*(4/π) ≤ 2 := by
    have hp' := Real.pi_gt_three
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hp).2 (by norm_num; linarith)
  unfold hr
  exact h.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc (abs_nonneg _))

#print axioms hr_lipschitz
def l1 : List ℤ → ℕ
  | [] => 0
  | k::ks => k.natAbs + l1 ks

theorem cs_abs_bound (θ : ℝ) (n : ℕ) (ks : List ℤ) :
    |cs θ n ks| ≤ (l1 ks : ℝ)/10^16 := by
  induction ks generalizing n with
  | nil => simp [cs,l1]
  | cons k ks ih =>
    rw [cs,l1,Nat.cast_add,add_div]
    apply (abs_add_le ..).trans
    refine add_le_add ?_ (ih _)
    rw [abs_mul,abs_div,abs_of_nonneg (show 0 ≤ (10:ℝ)^16 by positivity)]
    have heq : |(k:ℝ)| = k.natAbs := by rw [Nat.cast_natAbs,Int.cast_abs]
    rw [heq]
    exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)

theorem hr_bounded (a : ℝ) (ha : a ∈ Icc (0:ℝ) (π/2)) : |hr a| ≤ 1 := by
  let x := 4*a/π-1
  have hxl : -1≤x := by
    have h0 : 0 ≤ a := ha.1
    dsimp [x]; linarith [show 0≤4*a/π by positivity]
  have hxu : x≤1 := by
    have h1 : a ≤ π/2 := ha.2
    have h : 4*a/π ≤ 2 := (div_le_iff₀ Real.pi_pos).2 (by linarith)
    dsimp [x]; linarith
  have h := cs_abs_bound (arccos x) 1 coeffs
  rw [←poly_on_cos,cos_arccos hxl hxu] at h
  have hs : l1 coeffs = 4200225030033444 := by decide +kernel
  rw [hs] at h
  exact h.trans (by norm_num)

private theorem continuous_cl (ks : List ℤ) : Continuous (fun x => cl x ks) := by
  induction ks with
  | nil => simpa only [cl] using (continuous_const : Continuous (fun _ : ℝ => ((0:ℝ),(0:ℝ))))
  | cons k ks ih =>
    change Continuous (fun x => ((k:ℝ)/10^16+2*x*(cl x ks).1-(cl x ks).2,(cl x ks).1))
    refine Continuous.prodMk ?_ ih.fst
    exact (continuous_const.add ((continuous_const.mul continuous_id).mul ih.fst)).sub ih.snd

theorem continuous_hr : Continuous hr := by
  have h := continuous_cl coeffs
  have s : Continuous (fun a : ℝ => 4*a/π-1) :=
    ((continuous_const.mul continuous_id).div_const _).sub continuous_const
  exact ((continuous_id.mul h.fst).sub h.snd).comp s

noncomputable def witness (θ : ℝ) : ℝ := hr |θ|

theorem continuous_witness : Continuous witness := continuous_hr.comp continuous_abs
theorem witness_even : Function.Even witness := fun _ => by simp only [witness,abs_neg]
theorem witness_pos (a : ℝ) (ha : 0 ≤ a) : witness a = hr a := by
  rw [witness,abs_of_nonneg ha]

#print axioms hr_bounded
#print axioms continuous_witness
#print axioms witness_even
end A344388.HrBound

noncomputable section
namespace A344388.HrBound
theorem cl_equiv (x : ℝ) (ks : List ℤ) : cl x ks = A344388.High.cl x ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih => rw [cl, A344388.High.cl, ih]

theorem hr_equiv (a : ℝ) : hr a = A344388.High.hr a := by
  unfold hr A344388.High.hr poly A344388.High.poly
  rw [cl_equiv]
  rfl

#print axioms hr_equiv
end A344388.HrBound

namespace A344388.EndToEnd
theorem realHrCap : ∀a∈Set.Icc 0 (Real.pi/2), |High.hr a|≤1 := fun a ha=>HrBound.hr_equiv a ▸ HrBound.hr_bounded a ha
end A344388.EndToEnd

