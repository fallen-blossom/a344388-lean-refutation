import OuterMeshWithWeight
import FXInnerGauss
import FXRectCap
open Complex Real
namespace A344388.InnerGauss
open A344388.High A344388.QStrip LowContour
lemma actualArcBox {w:ℂ}{δ B:ℝ}(hw:0<w.re)(hd:0≤δ)(h1:δ<1)
 (i:|w.im|≤δ*‖w‖)(hu:Real.log ((1+δ)/(1-δ))≤Real.pi*B):
 |(4*Complex.arctan w/(Real.pi:ℂ)-1).re|≤1 ∧ |(4*Complex.arctan w/(Real.pi:ℂ)-1).im|≤B:=by
 have rr:(4*Complex.arctan w/(Real.pi:ℂ)-1).re=4*(Complex.arctan w).re/Real.pi-1:=by simp [Complex.sub_re,Complex.mul_re]
 have ii:(4*Complex.arctan w/(Real.pi:ℂ)-1).im=4*(Complex.arctan w).im/Real.pi:=by simp [Complex.sub_im,Complex.mul_im]
 rw[rr,ii,abs_div,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<4),abs_of_pos Real.pi_pos]
 obtain ⟨pr,pu⟩:=arcRe_mem hw
 constructor
 · rw[abs_le];constructor
   · nlinarith[div_nonneg (mul_nonneg (by norm_num:(0:ℝ)≤4) pr) Real.pi_pos.le]
   · have hi:4*(Complex.arctan w).re/Real.pi≤2:=(div_le_iff₀ Real.pi_pos).2 (by linarith)
     linarith
 · apply (div_le_iff₀ Real.pi_pos).2
   have hi:=arcIm_bound hd h1 i
   nlinarith
lemma coarse_exp_sector {z:ℂ}(hz:|z.im|≤7/10):|(Complex.exp z).im|≤13/20*‖Complex.exp z‖:=by
 rw[Complex.exp_im,abs_mul,abs_of_pos (Real.exp_pos _),Complex.norm_exp,mul_comm (13/20:ℝ)]
 apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
 have H:=coarse_angle z.im hz
 rw[Real.cos_two_mul_eq_one_sub] at H
 nlinarith [sq_abs (Real.sin z.im),abs_nonneg (Real.sin z.im)]
lemma coarse_amp {z:ℂ}(hz:|z.im|≤7/10): ‖hc (Complex.arctan (Complex.exp z))‖≤116108:=by
 have pp:0<(Complex.exp z).re:=exp_re_pos_of_abs_im_lt (hz.trans_lt (by linarith[Real.pi_gt_three]))
 have small: Real.log ((1+(13/20:ℝ))/(1-13/20))≤Real.pi*(1/2):=by
  have hi:=Real.sum_le_exp_of_nonneg (x:=(39/25:ℝ)) (by norm_num) 7
  have hz':(1+(13/20:ℝ))/(1-13/20)≤(∑i∈Finset.range 7,(39/25:ℝ)^i/(i.factorial:ℝ)):=by norm_num[Finset.sum_range_succ,Nat.factorial]
  have l:Real.log ((1+(13/20:ℝ))/(1-13/20))≤39/25:=(Real.log_le_iff_le_exp (by norm_num)).2 (hz'.trans hi)
  linarith [Real.pi_gt_d2]
 obtain ⟨a,b⟩:=actualArcBox pp (by norm_num) (by norm_num) (coarse_exp_sector hz) small
 exact rect8 _ a (by norm_num only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one];exact b)
lemma fine_amp {z:ℂ}(hz:|z.im|≤1/5): ‖hc (Complex.arctan (Complex.exp z))‖≤1/2:=by
 have pp:0<(Complex.exp z).re:=exp_re_pos_of_abs_im_lt (hz.trans_lt (by linarith[Real.pi_gt_three]))
 have small: Real.log ((1+(1/5:ℝ))/(1-1/5))≤Real.pi*(13/100):=by
  have hi:=Real.sum_le_exp_of_nonneg (x:=(407/1000:ℝ)) (by norm_num) 6
  have hz':(1+(1/5:ℝ))/(1-1/5)≤(∑i∈Finset.range 6,(407/1000:ℝ)^i/(i.factorial:ℝ)):=by norm_num[Finset.sum_range_succ,Nat.factorial]
  have l:Real.log ((1+(1/5:ℝ))/(1-1/5))≤407/1000:=(Real.log_le_iff_le_exp (by norm_num)).2 (hz'.trans hi)
  linarith [Real.pi_gt_d2]
 obtain ⟨a,b⟩:=actualArcBox pp (by norm_num) (by norm_num) (expSector hz) small
 have hg:=rect4 _ a (by norm_num only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one];exact b)
 norm_num only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] at hg
 exact hg
#print axioms coarse_amp
#print axioms fine_amp
end A344388.InnerGauss
