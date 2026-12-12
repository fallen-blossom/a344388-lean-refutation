import FXStrip4b0
import FXStrip4b1
import FXStrip4b2
import FXStrip4b3
import FXStrip8b0
import FXStrip8b1
import FXStrip8b2
import FXStrip8b3
import FXStrip8b4
import FXStrip8b5
import FXStrip8b6
import FXStrip8b7
import FXQStrip
namespace A344388.QStrip
open A344388.High
set_option maxHeartbeats 0
set_option maxRecDepth 25000
theorem discRat (z:ℂ)(q a b r:ℚ)(ha:0≤a)(hb:0≤b)(hr:0≤r)(hs:a^2+b^2≤r^2)
 (ex:|z.re-(q:ℝ)|≤(a:ℝ))(ey:|z.im|≤(b:ℝ)):‖z-(q:ℂ)‖≤(r:ℝ):=by
 have u:= (sq_le_sq₀ (abs_nonneg (z.re-q)) (by exact_mod_cast ha:(0:ℝ)≤a)).mpr ex
 have v:= (sq_le_sq₀ (abs_nonneg z.im) (by exact_mod_cast hb:(0:ℝ)≤b)).mpr ey
 rw[sq_abs] at u v
 have w: (a:ℝ)^2+(b:ℝ)^2≤(r:ℝ)^2:=by exact_mod_cast hs
 apply (sq_le_sq₀ (norm_nonneg _) (by exact_mod_cast hr)).mp
 rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
 simp only[Complex.ratCast_re,Complex.ratCast_im,sub_zero]
 nlinarith
theorem rect4 (z:ℂ)(h:|z.re|≤1)(i:|z.im|≤((13/100:ℚ):ℝ)):‖poly z coeffs‖≤((1/2:ℚ):ℝ):=by
 obtain ⟨l,u⟩:=abs_le.mp h
 by_cases x0:z.re≤(-2:ℝ)/4
 · apply strip_at ((-3:ℚ)/4) (3/10) (1/2) (by norm_num) _ data4b0
   apply discRat z ((-3:ℚ)/4) (1/4) (13/100) (3/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ i
   rw[abs_le];norm_num <;> constructor <;> linarith
 by_cases x1:z.re≤(0:ℝ)/4
 · apply strip_at ((-1:ℚ)/4) (3/10) (1/2) (by norm_num) _ data4b1
   apply discRat z ((-1:ℚ)/4) (1/4) (13/100) (3/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ i
   rw[abs_le];norm_num <;> constructor <;> linarith
 by_cases x2:z.re≤(2:ℝ)/4
 · apply strip_at ((1:ℚ)/4) (3/10) (1/2) (by norm_num) _ data4b2
   apply discRat z ((1:ℚ)/4) (1/4) (13/100) (3/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ i
   rw[abs_le];norm_num <;> constructor <;> linarith
 apply strip_at ((3:ℚ)/4) (3/10) (1/2) (by norm_num) _ data4b3
 apply discRat z ((3:ℚ)/4) (1/4) (13/100) (3/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ i
 rw[abs_le];norm_num <;> constructor <;> linarith
theorem rect8 (z:ℂ)(h:|z.re|≤1)(i:|z.im|≤((1/2:ℚ):ℝ)):‖poly z coeffs‖≤116108:=by
 obtain ⟨l,u⟩:=abs_le.mp h
 by_cases x0:z.re≤(-6:ℝ)/8
 · apply strip_at ((-7:ℚ)/8) (33/64) (116108) (by norm_num) _ data8b0
   apply discRat z ((-7:ℚ)/8) (1/8) (1/2) (33/64) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ i
   rw[abs_le];norm_num <;> constructor <;> linarith
 by_cases x1:z.re≤(-4:ℝ)/8
 · apply strip_at ((-5:ℚ)/8) (33/64) (116108) (by norm_num) _ data8b1
   apply discRat z ((-5:ℚ)/8) (1/8) (1/2) (33/64) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ i
   rw[abs_le];norm_num <;> constructor <;> linarith
 by_cases x2:z.re≤(-2:ℝ)/8
 · apply strip_at ((-3:ℚ)/8) (33/64) (116108) (by norm_num) _ data8b2
   apply discRat z ((-3:ℚ)/8) (1/8) (1/2) (33/64) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ i
   rw[abs_le];norm_num <;> constructor <;> linarith
 by_cases x3:z.re≤(0:ℝ)/8
 · apply strip_at ((-1:ℚ)/8) (33/64) (116108) (by norm_num) _ data8b3
   apply discRat z ((-1:ℚ)/8) (1/8) (1/2) (33/64) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ i
   rw[abs_le];norm_num <;> constructor <;> linarith
 by_cases x4:z.re≤(2:ℝ)/8
 · apply strip_at ((1:ℚ)/8) (33/64) (116108) (by norm_num) _ data8b4
   apply discRat z ((1:ℚ)/8) (1/8) (1/2) (33/64) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ i
   rw[abs_le];norm_num <;> constructor <;> linarith
 by_cases x5:z.re≤(4:ℝ)/8
 · apply strip_at ((3:ℚ)/8) (33/64) (116108) (by norm_num) _ data8b5
   apply discRat z ((3:ℚ)/8) (1/8) (1/2) (33/64) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ i
   rw[abs_le];norm_num <;> constructor <;> linarith
 by_cases x6:z.re≤(6:ℝ)/8
 · apply strip_at ((5:ℚ)/8) (33/64) (116108) (by norm_num) _ data8b6
   apply discRat z ((5:ℚ)/8) (1/8) (1/2) (33/64) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ i
   rw[abs_le];norm_num <;> constructor <;> linarith
 apply strip_at ((7:ℚ)/8) (33/64) (116108) (by norm_num) _ data8b7
 apply discRat z ((7:ℚ)/8) (1/8) (1/2) (33/64) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ i
 rw[abs_le];norm_num <;> constructor <;> linarith
#print axioms rect4
#print axioms rect8
end A344388.QStrip
