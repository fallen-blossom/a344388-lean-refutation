import FXActualTable
import Residual818
import N75Complete
import FGCutRow8998
open Real Finset
namespace A344388.InnerGauss
open A344388.Fixed A344388.Cert A344388.High A344388.Low A344388.Separable A344388.PackedTaylor A344388.FinalFine A344388.FineRun
private lemma triangle {I Q K B d e:ℝ}(h:|I-Q|≤d)(j:|Q-K-B|≤e):
 |I-K-B|≤d+e:=by
 rw[show I-K-B=(I-Q)+(Q-K-B) by ring]
 exact (abs_add_le _ _).trans (add_le_add h j)

theorem node_coarse (p:ℕ)(hp:p<893):
 let s:=param (-4024+4*(p:ℤ))
 |(∫v in (-36:ℝ)..(7/2:ℝ),realData s normG v)-Kreal hr (exp s)-lbda|≤53/10^10:=by
 let i:ℤ := -4024+4*(p:ℤ)
 let s:=param i
 change |(∫v in (-36:ℝ)..(7/2:ℝ),realData s normG v)-Kreal hr (exp s)-lbda|≤_
 have hL:(-32:ℝ)≤s:=by
  unfold s param i;push_cast
  have pp:(0:ℝ)≤p:=by positivity
  linarith
 have hU:s≤-456/128:=by
  have t:(p:ℝ)≤892:=by exact_mod_cast (show p≤892 by omega)
  unfold s param i;push_cast;linarith
 have hi:=coarse_integrated s hL hU
 by_cases h:p<818
 · have y:=EndToEnd.residual818 p h
   change |(∑j∈range 1293,qW j*realData s normG (v0 j))-Kreal hr (exp s)-lbda|≤50020001/(10:ℝ)^16 at y
   exact (triangle hi y).trans (by norm_num)
 · have y:=Cohort75.residual75 (p-818) (by omega)
   have q:idx (-752) (p-818)=i:=by unfold idx i;rw[Nat.cast_sub (by omega : 818≤p)];norm_num;ring
   rw[q] at y
   exact (triangle hi y).trans (by norm_num)

theorem node_fine (i:ℤ)(hL : (-526 : ℤ) ≤ i) (hU : i ≤ 370):
 let s:=param i
 |(∫v in (-36:ℝ)..(7/2:ℝ),realData s normG v)-Kreal hr (exp s)-lbda|≤53/10^10:=by
 let p:ℕ:=(i+526).toNat
 have ep:(p:ℤ)=i+526:=Int.toNat_of_nonneg (by omega)
 have ei:iFine p=i:=by unfold iFine;omega
 have hp:p<897:=by omega
 have y:=verifiedFine897 p hp
 rw[ei] at y
 have ls : (-5:ℝ) ≤ param i :=by
  unfold param
  have t : (-526:ℝ) ≤ (i:ℝ):=by exact_mod_cast hL
  linarith
 have us:param i ≤ 370/128:=by
  unfold param
  have t:(i:ℝ) ≤ 370:=by exact_mod_cast hU
  linarith
 exact (triangle (fine_integrated (param i) ls us) y).trans (by norm_num)
#print axioms node_coarse
#print axioms node_fine
end A344388.InnerGauss
