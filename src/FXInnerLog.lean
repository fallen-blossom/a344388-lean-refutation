import FXInnerArc
open Complex
namespace A344388.InnerGauss
open LowContour
theorem log_quadratic (z:ℂ)(s:ℝ)(K:ℝ)(hz:|z.im|<Real.pi/4)
 (lower: -K≤2*s)(upper: ‖Complex.exp z‖^2+(Real.exp s)^2≤ Real.exp K):
 ‖Complex.log ((Complex.exp z)^2+((Real.exp s):ℂ)^2)‖≤K+4:=by
 let w:ℂ:=(Complex.exp z)^2+((Real.exp s):ℂ)^2
 have low : Real.exp (-K)≤‖w‖:=by
  calc
   Real.exp (-K)≤Real.exp (2*s):=Real.exp_le_exp.mpr lower
   _=(Real.exp s)^2:=by simpa using Real.exp_nat_mul s 2
   _≤w.re:=by
    dsimp only[w];rw[Complex.add_re,←Complex.ofReal_pow,Complex.ofReal_re]
    linarith[exp_sq_re_pos_of_abs_im_lt hz]
   _≤‖w‖ :=Complex.re_le_norm _
 have up: ‖w‖≤Real.exp K:=by
  apply le_trans (norm_add_le _ _)
  simpa [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos s)] using upper
 have a:=Real.log_le_log (Real.exp_pos _) low
 have b:=Real.log_le_log ((Real.exp_pos _).trans_le low) up
 rw[Real.log_exp] at a b
 change ‖Complex.log w‖≤K+4
 apply (Complex.norm_le_abs_re_add_abs_im _).trans
 rw[Complex.log_re,Complex.log_im]
 exact add_le_add (abs_le.mpr ⟨a,b⟩) ((Complex.abs_arg_le_pi _).trans Real.pi_lt_four.le)

theorem fine_log {z:ℂ}{s:ℝ}(hz:|z.im|≤1/5)(hs: -5≤s)(ht:‖Complex.exp z‖≤41)(hr:(Real.exp s)^2≤328):
 ‖Complex.log ((Complex.exp z)^2+((Real.exp s):ℂ)^2)‖≤14:=by
 have hi: 2010≤Real.exp (10:ℝ):= by
  have h:=Real.sum_le_exp_of_nonneg (x:=(10:ℝ)) (by norm_num) 8
  norm_num[Finset.sum_range_succ,Nat.factorial] at h;linarith
 have h:=log_quadratic z s 10 (hz.trans_lt (by linarith[Real.pi_gt_three])) (by linarith)
    (by nlinarith[hi,sq_nonneg ‖Complex.exp z‖,norm_nonneg (Complex.exp z),
                 mul_self_le_mul_self (norm_nonneg _) ht])
 exact h.trans_eq (by norm_num)

theorem coarse_log {z:ℂ}{s:ℝ}(hz:|z.im|≤7/10)(hs: -32≤s)(ht:‖Complex.exp z‖≤75)(hr:(Real.exp s)^2≤1):
 ‖Complex.log ((Complex.exp z)^2+((Real.exp s):ℂ)^2)‖≤74:=by
 have hi:5626≤Real.exp (70:ℝ):=by
  have h:=Real.sum_le_exp_of_nonneg (x:=(70:ℝ)) (by norm_num) 4
  norm_num[Finset.sum_range_succ,Nat.factorial] at h;linarith
 have h:=log_quadratic z s 70 (hz.trans_lt (by linarith[Real.pi_gt_three])) (by linarith)
    (by nlinarith[hi,mul_self_le_mul_self (norm_nonneg _) ht])
 exact h.trans_eq (by norm_num)
#print axioms fine_log
#print axioms coarse_log
end A344388.InnerGauss
