import FXNodesReady
import RealTails

namespace LowContour
open Real Set MeasureTheory
noncomputable def lowJoined (h : ℝ → ℝ) (s v : ℝ) :=
  (1/Real.sqrt (2*Real.pi))*Real.exp v*
    Real.exp (-(Real.exp v)^2/2)*Real.exp (-(Real.exp s)^2/2)*
    (Real.exp (Real.exp (v+s))+Real.exp (-Real.exp (v+s)))*
    (s+(Real.log (1+(Real.exp (v-s))^2)/2+h (Real.arctan (Real.exp (v-s)))))

end LowContour

open MeasureTheory Set Real
open scoped Interval Topology
namespace LowContour

theorem hNative_cl_eq (x : ℝ) (cs : List ℤ) :
    A344388.HrBound.cl x cs = A344388.High.cl x cs := by
  induction cs with
  | nil => rfl
  | cons k ks ih => simp only [A344388.HrBound.cl,A344388.High.cl,ih]

theorem hNative_hr_eq (x : ℝ) :
    A344388.HrBound.hr x = A344388.High.hr x := by
  have hc : A344388.HrBound.coeffs=A344388.High.coeffs := rfl
  unfold A344388.HrBound.hr A344388.High.hr A344388.HrBound.poly A344388.High.poly
  rw [hc,hNative_cl_eq]

theorem hNative_witness_eq {x:ℝ} (hx : 0 ≤ x) :
    A344388.HrBound.witness x = A344388.High.hr x := by
  unfold A344388.HrBound.witness
  rw [abs_of_nonneg hx,hNative_hr_eq]

theorem nativeLow_eq (s v : ℝ) :
    lowJoined A344388.HrBound.witness s v = A344388.Low.realData s A344388.High.normG v := by
  unfold lowJoined A344388.Low.realData A344388.High.normG
  rw [hNative_witness_eq (Real.arctan_nonneg.mpr (Real.exp_pos _).le)]

noncomputable def exactBaseline : ℝ := 5588262330844/100000000000000

def smallNodeBound (s : ℝ) : Prop :=
  |(∫ v in (-36:ℝ)..(7/2), A344388.Low.realData s A344388.High.normG v) -
      A344388.High.Kreal A344388.High.hr (exp s) - exactBaseline| ≤ 53/10^10

theorem exactLowMid
    (hc : ∀ p : ℕ, p < 893 → smallNodeBound ((-4024:ℝ)/128+(p:ℝ)/32))
    (hf : ∀ p : ℕ, p < 897 → smallNodeBound ((-526:ℝ)/128+(p:ℝ)/128))
    (s : ℝ) (hs : s ∈ Icc (-31:ℝ) (Real.log 16)) :
    (∫ v : ℝ, lowJoined A344388.HrBound.witness s v) -
      Real.log (Real.sqrt (1+(Real.exp s)^2)) -
      A344388.HrBound.witness (Real.arctan (Real.exp s)) ≤
      5588262330844/100000000000000 + 24/1000000000 := by
  have h := lowGlobalWithTail exactBaseline (by norm_num [exactBaseline]) hc hf hs
  simp only [nativeLow_eq]
  rw [Real.log_sqrt (by positivity),hNative_witness_eq
    (Real.arctan_nonneg.mpr (Real.exp_pos s).le)]
  unfold A344388.High.Kreal exactBaseline at h
  rw [abs_of_nonneg (Real.exp_pos _).le] at h
  linarith [(abs_lt.mp h).2]

end LowContour
#print axioms LowContour.exactLowMid

namespace LowContour
open Real Set A344388.High A344388.Fixed

theorem coarsePoints_closed (p : ℕ) (hp : p < 893) :
    smallNodeBound ((-4024:ℝ)/128+(p:ℝ)/32) := by
  have q := A344388.InnerGauss.node_coarse p hp
  have he : param (-4024+4*(p:ℤ)) = (-4024:ℝ)/128+(p:ℝ)/32 := by
    unfold param
    push_cast
    ring
  unfold smallNodeBound exactBaseline
  dsimp only at q
  rw [he] at q
  simpa only [A344388.PackedTaylor.lbda, show (10:ℝ)^14=100000000000000 by norm_num] using q

theorem finePoints_closed (p : ℕ) (hp : p < 897) :
    smallNodeBound ((-526:ℝ)/128+(p:ℝ)/128) := by
  let i : ℤ := -526+(p:ℤ)
  have lo : (-526:ℤ) ≤ i := by dsimp [i]; omega
  have hi : i ≤ 370 := by dsimp [i]; omega
  have q := A344388.InnerGauss.node_fine i lo hi
  have he : param i = (-526:ℝ)/128+(p:ℝ)/128 := by
    unfold param i
    push_cast
    ring
  unfold smallNodeBound exactBaseline
  dsimp only at q
  rw [he] at q
  simpa only [A344388.PackedTaylor.lbda, show (10:ℝ)^14=100000000000000 by norm_num] using q

theorem verifiedLowMid (s : ℝ) (hs : s ∈ Icc (-31:ℝ) (Real.log 16)) :
    (∫ v : ℝ, lowJoined A344388.HrBound.witness s v) -
      Real.log (Real.sqrt (1+(Real.exp s)^2)) -
      A344388.HrBound.witness (Real.arctan (Real.exp s)) ≤
      5588262330844/100000000000000 + 24/1000000000 :=
  exactLowMid coarsePoints_closed finePoints_closed s hs

end LowContour
#print axioms LowContour.verifiedLowMid
