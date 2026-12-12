import FinePoisson
import FGFlags
set_option maxRecDepth 10000
namespace A344388.FineRun
open Fixed PackedTaylor Poisson
def nextP (m p:Box)(k:ℕ):Box:=
 let c:=mult Qscale m p
 ⟨c.lo/(k+1:ℤ), up c.hi (k+1)⟩
theorem prob_succ (x:ℝ)(k:ℕ):prob x (k+1)=((x^2/2)*prob x k)/(k+1):=by
 unfold prob;rw [Nat.factorial_succ,pow_succ];push_cast
 have hh:(k.factorial:ℝ)≠0:=by positivity
 field_simp; ring
theorem weight_succ (k:ℕ):weight (k+1)=weight k*((2*k+2)/(2*k+1)):=
 by
  have h:=Nat.succ_mul_centralBinom_succ k
  simp only [Nat.centralBinom_eq_two_mul_choose] at h
  have he: ((k:ℝ)+1)*((2*(k+1)).choose (k+1):ℝ)=2*(2*k+1)*((2*k).choose k:ℝ):=by exact_mod_cast h
  have h0:((2*k).choose k:ℝ)≠0:=by exact_mod_cast (Nat.choose_pos (show k≤2*k by omega)).ne'
  have h1:((2*(k+1)).choose (k+1):ℝ)≠0:=by exact_mod_cast (Nat.choose_pos (show k+1≤2*(k+1) by omega)).ne'
  have h2:2*(k:ℝ)+1≠0:=by positivity
  unfold weight;rw [pow_succ];field_simp
  linear_combination -2*he
theorem mean_sound (z x)(hz:encl Qscale z x):encl Qscale (meanB z) (x^2/2):=by
  simpa only [meanB, div_eq_mul_inv,one_mul, pow_two,mul_comm (2:ℝ)⁻¹] using
    mult_encl Qscale_pos (half_enc Qscale) (mult_encl Qscale_pos hz hz)
def divN (b:Box)(n:ℕ):Box:=⟨b.lo/(n:ℤ),up b.hi n⟩
lemma divN_sound {S:ℤ} {b:Box}{x:ℝ}(hb:encl S b x){n:ℕ}(hn:0<n):
  encl S (divN b n) (x/n):=by
  have hnz:0<(n:ℤ):=by exact_mod_cast hn
  have hnr:0<(n:ℝ):=by exact_mod_cast hn
  have l:(↑(b.lo/(n:ℤ)):ℝ)*(n:ℝ)≤(b.lo:ℝ):=by exact_mod_cast downInt b.lo n hnz
  have u:(b.hi:ℝ)≤(up b.hi n:ℝ)*(n:ℝ):=by exact_mod_cast upInt b.hi n hnz
  constructor
  · change _ ≤ (S:ℝ)*(x/n);rw [←mul_div_assoc];exact (le_div_iff₀ hnr).mpr (l.trans hb.1)
  · change (S:ℝ)*(x/n)≤_;rw [←mul_div_assoc];exact (div_le_iff₀ hnr).mpr (hb.2.trans u)
lemma nextP_sound (m p:Box) (x:ℝ)(k:ℕ)(hm:encl Qscale m (x^2/2))(hp:encl Qscale p (prob x k)):
  encl Qscale (nextP m p k) (prob x (k+1)):=by
  rw [prob_succ]
  simpa only [Nat.cast_succ,Nat.cast_add,Nat.cast_one,divN,nextP] using divN_sound (mult_encl Qscale_pos hm hp) (Nat.succ_pos k)
def pvec (i:ℤ):ℕ→Box
 | 0 => (eGauss Qscale (X Qscale i)).box
 | k+1 => nextP (meanB (X Qscale i).box) (pvec i k) k
theorem pvec_sound (i:ℤ)(guard:(eGauss Qscale (X Qscale i)).ok=true)(k:ℕ):
 encl Qscale (pvec i k) (prob (Real.exp (param i)) k):=by
 induction k with
 | zero =>
   simpa [pvec,prob,neg_div] using eGauss_ok Qscale_pos _ (xok Qscale_pos i) guard
 | succ k ih =>exact nextP_sound _ _ _ _ (mean_sound _ _ (xok Qscale_pos i rfl)) ih
def weightB :ℕ→Box
 | 0 => exactInt E 1
 | k+1 => mult E (weightB k) (rat E (2*k+2:ℤ) (2*k+1))
theorem weightB_sound (k:ℕ):encl E (weightB k) (weight k):=by
 induction k with
 | zero =>simpa [weightB,weight] using exact_encl E 1
 | succ k ih =>
   rw [weight_succ]
   apply mult_encl (by decide +kernel) ih
   convert (rat_encl E (2*k+2:ℤ) (2*k+1) (by omega)) using 1 <;>push_cast <;>ring
#print axioms pvec_sound
#print axioms weightB_sound
end A344388.FineRun
