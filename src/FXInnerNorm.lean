import FXActualFold
open Complex
namespace A344388.InnerGauss
open A344388.High LowContour
lemma normalizer : ‖(normG:ℂ)‖≤2/5:=by
 have hπ : (5/2:ℝ)^2≤2*Real.pi:=by linarith[Real.pi_gt_d2]
 have hs : (5/2:ℝ)≤Real.sqrt (2*Real.pi):=(Real.le_sqrt (by norm_num) (by positivity)).2 hπ
 rw[Complex.norm_real,Real.norm_eq_abs];unfold normG
 rw[abs_of_pos (by positivity),div_le_iff₀ (by positivity)]
 linarith
lemma small8100 : Real.exp 8≤3100:=by
 have h : Real.exp (1:ℝ)<(2718281829:ℝ)/1000000000:=by linarith [Real.exp_one_lt_d9]
 have e:Real.exp 8=(Real.exp 1)^8:=by simpa using Real.exp_nat_mul (1:ℝ) 8
 rw[e];have q:=pow_le_pow_left₀ (Real.exp_pos _).le h.le 8
 exact q.trans (by norm_num)
lemma capamp {s:ℝ}{z:ℂ}{b l:ℝ}
 (hb:‖hc (Complex.arctan (Complex.exp (z-(s:ℂ))))‖≤b)
 (hl:‖Complex.log (Complex.exp z^2+((Real.exp s):ℂ)^2)‖≤l):
 ‖Complex.log (Complex.exp z^2+((Real.exp s):ℂ)^2)/2+complexWitness (Complex.arctan (Complex.exp (z-(s:ℂ))))‖≤l/2+b:=by
 rw[witness_hc];apply (norm_add_le _ _).trans
 rw[norm_div];norm_num only [Complex.norm_ofNat]
 linarith
theorem inner_coarse {s:ℝ}{z:ℂ}(hz:|z.im|≤7/10)(hs: -32≤s)(hr:Real.exp s≤1/32)(ht:‖Complex.exp z‖≤75):
 ‖inner s z‖≤189000:=by
 have a:=coarse_amp (z:=z-(s:ℂ)) (by simpa only[Complex.sub_im,Complex.ofReal_im,sub_zero] using hz)
 have l:=coarse_log hz hs ht (by nlinarith [mul_self_le_mul_self (Real.exp_pos s).le hr])
 have b:=capamp a l
 have g:=coarse_gaussian (r:=Real.exp s) hz (by simpa [abs_of_pos (Real.exp_pos s)] using hr)
 unfold inner;rw[norm_mul,norm_mul,norm_mul, mul_assoc ‖(normG:ℂ)‖]
 have e:=mul_le_mul g b (norm_nonneg _) (by norm_num)
 calc
  _=‖(normG:ℂ)‖*(_*_):=by ring
  _≤(2/5)*(2*(512/253)*(74/2+116108)):=mul_le_mul normalizer e (by positivity) (by norm_num)
  _≤189000:=by norm_num
theorem inner_fine {s:ℝ}{z:ℂ}(hz:|z.im|≤1/5)(hs: -5≤s)(hr:(Real.exp s)^2≤328)(ht:‖Complex.exp z‖≤41):
 ‖inner s z‖≤770000:=by
 have a:=fine_amp (z:=z-(s:ℂ)) (by simpa only[Complex.sub_im,Complex.ofReal_im,sub_zero] using hz)
 have l:=fine_log hz hs ht hr
 have b:=capamp a l
 have g:= (fine_gaussian hz hr).trans (mul_le_mul_of_nonneg_left small8100 (by norm_num))
 unfold inner;rw[norm_mul,norm_mul,norm_mul]
 have p:=mul_le_mul normalizer ht (norm_nonneg _) (by norm_num)
 have q:=mul_le_mul p g (norm_nonneg _) (by norm_num)
 exact (mul_le_mul q b (norm_nonneg _) (by norm_num)).trans (by norm_num)
#print axioms inner_coarse
#print axioms inner_fine
end A344388.InnerGauss
