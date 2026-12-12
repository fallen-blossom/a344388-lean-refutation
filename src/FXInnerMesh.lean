import FXInnerNorm
open Complex Metric Finset
namespace A344388.InnerGauss
open A344388.High LowContour
lemma coarseMeshConst (hh:(0:ℝ)<1/32):
 (7/10:ℝ)*(189000*(∏ y∈meshRadii (1/32) hh,y^2)/
  ((∏ y∈meshRadii (1/32) hh,((7/10:ℝ)^2-y^2))*(7/10-1/64))) < 3/10^12:=by
 simp only [meshRadii,Finset.prod_map,Function.Embedding.coeFn_mk]
 norm_num[Finset.prod_range_succ]
lemma fineMeshConst (hh:(0:ℝ)<1/128):
 (1/5:ℝ)*(770000*(∏ y∈meshRadii (1/128) hh,y^2)/
  ((∏ y∈meshRadii (1/128) hh,((1/5:ℝ)^2-y^2))*(1/5-1/256))) < 11/10^14:=by
 simp only [meshRadii,Finset.prod_map,Function.Embedding.coeFn_mk]
 norm_num[Finset.prod_range_succ]

lemma expFour : Real.exp (4:ℝ)≤55:=by
 have hx:Real.exp (1:ℝ)≤(272:ℝ)/100:= by linarith [Real.exp_one_lt_d9]
 have h:Real.exp 4=(Real.exp 1)^4:=by simpa using Real.exp_nat_mul (1:ℝ) 4
 rw[h];exact (pow_le_pow_left₀ (Real.exp_pos _).le hx 4).trans (by norm_num)
lemma coarseExp (x:ℝ)(hx:x≤42/10):Real.exp x≤75:=by
 apply (Real.exp_le_exp.mpr hx).trans
 rw[show (42/10:ℝ)=4+1/5 by norm_num,Real.exp_add]
 have t:Real.exp (1/5)≤5/4:= (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans_eq (by norm_num)
 exact (mul_le_mul expFour t (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
lemma fineExp (x:ℝ)(hx:x≤37/10):Real.exp x≤41:=by
 apply (Real.exp_le_exp.mpr hx).trans
 rw[show (37/10:ℝ)=4-3/10 by norm_num,Real.exp_sub,div_le_iff₀ (Real.exp_pos _)]
 have h:=Real.sum_le_exp_of_nonneg (x:=(3/10:ℝ)) (by norm_num) 3
 norm_num[sum_range_succ,Nat.factorial] at h;linarith[expFour]

theorem coarse_panel {s c x:ℝ}(hs:-32≤s)(hr:Real.exp s≤1/32)(hc:c≤7/2)(hx:|x-c|≤1/64):
 let A:=meshRadii (1/32) (by norm_num)
 let S:=joinedNodes A (c:ℂ)
 ‖inner s (x:ℂ)-∑i∈S,fillWeight S (x:ℂ) i*inner s i‖ < 3/10^12:=by
 let A:=meshRadii (1/32) (by norm_num)
 have hf:DiffContOnCl ℂ (inner s) (ball (c:ℂ) (7/10)):=by
  refine DifferentiableOn.diffContOnCl_ball (U:=closedBall (c:ℂ) (7/10)) ?_ (by rfl)
  intro z hz;apply DifferentiableAt.differentiableWithinAt;apply inner_diff
  exact (closedDisc_coords hz).2.trans_lt (by linarith[Real.pi_gt_three])
 have hv:∀z∈sphere (c:ℂ) (7/10),‖inner s z‖≤189000:=by
  intro z hz;obtain ⟨hc',hi⟩:=closedDisc_coords (sphere_subset_closedBall hz)
  apply inner_coarse hi hs hr;rw[Complex.norm_exp];apply coarseExp;linarith[(abs_le.mp hc').2]
 have ha:∀y∈A,0<y∧(1/64:ℝ)≤y∧y<7/10:=by
  intro y hy;obtain ⟨p,l,u⟩:=meshRadii_pos (by norm_num:(0:ℝ)<1/32) hy
  exact ⟨p,by linarith,by linarith⟩
 exact (pairedInterpolationError (A:=A) (by norm_num) (by norm_num) (by norm_num) hf hx ha hv).trans_lt (coarseMeshConst _)
theorem fine_panel {s c x:ℝ}(hs:-5≤s)(hr:(Real.exp s)^2≤328)(hc:c≤7/2)(hx:|x-c|≤1/256):
 let A:=meshRadii (1/128) (by norm_num)
 let S:=joinedNodes A (c:ℂ)
 ‖inner s (x:ℂ)-∑i∈S,fillWeight S (x:ℂ) i*inner s i‖ < 11/10^14:=by
 let A:=meshRadii (1/128) (by norm_num)
 have hf:DiffContOnCl ℂ (inner s) (ball (c:ℂ) (1/5)):=by
  refine DifferentiableOn.diffContOnCl_ball (U:=closedBall (c:ℂ) (1/5)) ?_ (by rfl)
  intro z hz;apply DifferentiableAt.differentiableWithinAt;apply inner_diff
  exact (closedDisc_coords hz).2.trans_lt (by linarith[Real.pi_gt_three])
 have hv:∀z∈sphere (c:ℂ) (1/5),‖inner s z‖≤770000:=by
  intro z hz;obtain ⟨hc',hi⟩:=closedDisc_coords (sphere_subset_closedBall hz)
  apply inner_fine hi hs hr;rw[Complex.norm_exp];apply fineExp;linarith[(abs_le.mp hc').2]
 have ha:∀y∈A,0<y∧(1/256:ℝ)≤y∧y<1/5:=by
  intro y hy;obtain ⟨p,l,u⟩:=meshRadii_pos (by norm_num:(0:ℝ)<1/128) hy
  exact ⟨p,by linarith,by linarith⟩
 exact (pairedInterpolationError (A:=A) (by norm_num) (by norm_num) (by norm_num) hf hx ha hv).trans_lt (fineMeshConst _)
#print axioms coarse_panel
#print axioms fine_panel
end A344388.InnerGauss
