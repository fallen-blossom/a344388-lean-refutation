import FXInnerArc
open Complex
namespace A344388.InnerGauss
open A344388.High LowContour
lemma exp_difference (z:ℂ) :
  (Complex.exp z).re^2 - (Complex.exp z).im^2 =
    ‖Complex.exp z‖^2 * Real.cos (2*z.im) :=by
  calc _ = (Complex.exp z ^ 2).re := by simp only[pow_two,Complex.mul_re]
       _ = _ := by
         rw[←Complex.exp_nat_mul z 2,Complex.exp_re,Complex.norm_exp,←Real.exp_nat_mul z.re 2]
         norm_num [Complex.mul_re,Complex.mul_im]

lemma gaussian_exponent (z:ℂ)(r:ℝ):
 ‖gaussC z r‖=Real.exp ((z.im^2-(z.re-r)^2)/2):=by
 rw[gaussC_norm,←Real.exp_add];congr 1;ring

theorem coarse_gaussian {z:ℂ}{r:ℝ}(hz:|z.im|≤7/10)(hr:|r|≤1/32):
 ‖Complex.exp z‖*‖gaussC (Complex.exp z) r + gaussC (-(Complex.exp z)) r‖≤2*(512/253:ℝ):=by
 let v:=Complex.exp z
 have ht:0≤‖v‖:=norm_nonneg _
 have bound : ‖v‖^2/6 ≤ v.re^2-v.im^2 :=by
  dsimp[v];rw[exp_difference]
  nlinarith [mul_le_mul_of_nonneg_left (coarse_angle z.im hz) (sq_nonneg ‖Complex.exp z‖)]
 have one : ‖v‖*‖gaussC v r‖≤512/253:=by
  rw[gaussian_exponent];exact coarse_shift ht (Complex.abs_re_le_norm _) hr bound
 have two : ‖v‖*‖gaussC (-v) r‖≤512/253:=by
  rw[gaussian_exponent];exact coarse_shift ht (by simpa using Complex.abs_re_le_norm v) hr (by simpa using bound)
 have hnorm:=mul_le_mul_of_nonneg_left (norm_add_le (gaussC v r) (gaussC (-v) r)) ht
 change ‖v‖*‖gaussC v r + gaussC (-v) r‖≤_
 nlinarith

theorem fine_gaussian {z:ℂ}{r:ℝ}(hz:|z.im|≤1/5)(hr:r^2≤328):
 ‖gaussC (Complex.exp z) r + gaussC (-(Complex.exp z)) r‖≤2*Real.exp 8:=by
 let v:=Complex.exp z
 have hsin: |v.im|≤(1/5)*‖v‖:=expSector hz
 have sq:(v.im)^2≤((1/5:ℝ)*‖v‖)^2:=by
  have q:=pow_le_pow_left₀ (abs_nonneg v.im) hsin 2;simpa only [sq_abs] using q
 have mass : ‖v‖^2=v.re^2+v.im^2:=by
  rw[Complex.sq_norm,Complex.normSq_apply];ring
 have pos:0<‖v‖:=norm_pos_iff.mpr (Complex.exp_ne_zero z)
 have D : 0<v.re^2-v.im^2:=by nlinarith [sq_pos_of_pos pos]
 have B : 23*v.im^2≤v.re^2-v.im^2:=by nlinarith
 have one : ‖gaussC v r‖≤Real.exp 8:=by
  rw[gaussian_exponent];exact Real.exp_le_exp.mpr (fine_shift D B hr)
 have two : ‖gaussC (-v) r‖≤Real.exp 8:=by
  rw[gaussian_exponent];apply Real.exp_le_exp.mpr;exact fine_shift (by simpa only[Complex.neg_re,Complex.neg_im,neg_sq] using D) (by simpa only[Complex.neg_re,Complex.neg_im,neg_sq] using B) hr
 change ‖gaussC v r + gaussC (-v) r‖≤_
 linarith [norm_add_le (gaussC v r) (gaussC (-v) r)]
#print axioms coarse_gaussian
#print axioms fine_gaussian
end A344388.InnerGauss
