import FXGlobalPhysical
import FineGrid
open Real Finset Complex MeasureTheory
noncomputable section
namespace A344388.InnerGauss
open A344388.InnerMoment A344388.High A344388.Low A344388.Fixed A344388.Cert A344388.FineRun A344388.Separable
theorem coarse_integrated (s:ℝ)(hs:-32≤s)(hU:s≤ -456/128):
 |(∫v in (-36:ℝ)..(7/2:ℝ),realData s normG v)-
 (∑j∈range 1293,qW j*realData s normG (v0 j))|≤(1185:ℝ)/10^13:=by
 have hr:Real.exp s≤1/32:=by
  apply (Real.exp_le_exp.mpr hU).trans
  rw[show (-456/128:ℝ)= -(456/128:ℝ) by ring,Real.exp_neg,inv_eq_one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  have k:=Real.sum_le_exp_of_nonneg (x:=(456/128:ℝ)) (by norm_num) 10
  norm_num[Finset.sum_range_succ,Nat.factorial] at k;linarith
 have eg:=global_error 1264 (-36) (1/32) (3/10^12) (by norm_num) (realData s normG) (cont_data s)
 have step:∀i∈range 1264,|(∫ x in (0:ℝ)..1, realData s normG (left (-36) (1/32) i+1/32*x))-
   quad (fun x=>realData s normG (left (-36) (1/32) i+1/32*x))|≤3/10^12:=by
  intro i hi;apply coarse_physical_cell hs hr
  have q:(i:ℝ)≤1263:=by exact_mod_cast (show i≤1263 by simpa using (Nat.le_of_lt_succ (mem_range.mp hi)))
  unfold left;linarith
 have e:=eg step
 have wi (j:ℕ): (1/32:ℝ)*(wInt 1264 j:ℝ)/(D:ℝ)=qW j:=by unfold qW;push_cast;ring
 have ar (j:ℕ): InnerMoment.arg (-36) (1/32) j=v0 j:=by unfold InnerMoment.arg v0 sampleIx;push_cast;ring
 simp only[wi,ar] at e
 rw[show (-36:ℝ)+(1264:ℕ)*(1/32)=7/2 by norm_num] at e
 exact e.trans (by norm_num)

theorem fine_integrated (s:ℝ)(hs:-5≤s)(hU:s≤370/128):
 |(∫v in (-36:ℝ)..(7/2:ℝ),realData s normG v)-
 (∑j∈range 5085,fineW j*realData s normG (fineV j))|≤(435:ℝ)/10^14:=by
 have hr:(Real.exp s)^2≤328:=by
  have hu:Real.exp s≤1800455893510182946/10^17:=(Real.exp_le_exp.mpr hU).trans mesh_exp_370.2
  exact (pow_le_pow_left₀ (Real.exp_pos _).le hu 2).trans (by norm_num)
 have eg:=global_error 5056 (-36) (1/128) (11/10^14) (by norm_num) (realData s normG) (cont_data s)
 have step:∀i∈range 5056,|(∫ x in (0:ℝ)..1, realData s normG (left (-36) (1/128) i+1/128*x))-
   quad (fun x=>realData s normG (left (-36) (1/128) i+1/128*x))|≤11/10^14:=by
  intro i hi;apply fine_physical_cell hs hr
  have q:(i:ℝ)≤5055:=by exact_mod_cast (show i≤5055 by simpa using (Nat.le_of_lt_succ (mem_range.mp hi)))
  unfold left;linarith
 have e:=eg step
 have wi (j:ℕ): (1/128:ℝ)*(wInt 5056 j:ℝ)/(D:ℝ)=fineW j:=by unfold fineW;ring
 have ar (j:ℕ):InnerMoment.arg (-36) (1/128) j=fineV j:=by unfold InnerMoment.arg fineV param sampleIx;push_cast;ring
 simp only[wi,ar] at e
 rw[show (-36:ℝ)+(5056:ℕ)*(1/128)=7/2 by norm_num] at e
 exact e.trans (by norm_num)
#print axioms coarse_integrated
#print axioms fine_integrated
end A344388.InnerGauss
end
