import Core818
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.GCongr
namespace A344388.Scalar
noncomputable section
open Real Set Finset
theorem exp17 (x:ℝ) (h:|x|≤7/20) :
    |Real.exp x - ∑ i∈range 18,x^i/(i.factorial:ℝ)| ≤ 1/10^22 := by
  have e:=Real.exp_bound (x:=x) (by linarith : |x|≤1) (n:=18) (by decide)
  exact e.trans (calc
    _ ≤ (7/20:ℝ)^18*(↑(18+1:ℕ)/((↑(18:ℕ).factorial:ℝ)*18)) := by gcongr <;> norm_num
    _ ≤ _ := by norm_num [Nat.factorial])
def oddApprox (c:ℝ) (n:ℕ) (x:ℝ) := ∑ i∈range n, c^i * x^(2*i+1) / ((2*i+1:ℕ):ℝ)
def geom (c:ℝ) (n:ℕ) (x:ℝ) := ∑ i∈range n, (c*x^2)^i
theorem odd_deriv (c:ℝ) (n:ℕ) (x:ℝ) :
    HasDerivAt (oddApprox c n) (geom c n x) x := by
  unfold oddApprox geom
  apply HasDerivAt.fun_sum
  intro i hi
  have d:=(((hasDerivAt_pow (2*i+1) x).const_mul (c^i)).div_const (((2*i+1:ℕ):ℝ)))
  apply d.congr_deriv
  symm
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,mul_pow,←pow_mul]
  have hh : (2*(i:ℝ)+1)≠0 := by positivity
  field_simp
theorem odd_zero (c:ℝ) (n:ℕ): oddApprox c n 0=0 := by simp [oddApprox]
theorem odd_neg (c:ℝ) (n:ℕ) (x:ℝ): oddApprox c n (-x)= -oddApprox c n x := by
  simp only [oddApprox,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi;rw [pow_succ,pow_succ,(Even.mul_right (even_two) i).neg_pow];ring
theorem diff_geom {c x:ℝ} (n:ℕ) (hh:1-c*x^2≠0) :
    1/(1-c*x^2)-geom c n x=(c*x^2)^n/(1-c*x^2) := by
  have h:=geom_sum_mul_neg (c*x^2) n
  unfold geom;field_simp [hh];linarith
lemma coeff_est {f g:ℝ→ℝ} {x K:ℝ} (hx:0≤x) (hK:0≤K) (k:ℕ)
    (hf:∀t∈Icc 0 x, HasDerivAt f (g t) t)
    (hg:ContinuousOn g (Icc 0 x)) (hb:∀t∈Icc 0 x, |g t|≤K*t^k):
    |f x-f 0|≤K*x^(k+1)/(k+1) := by
  have hi : IntervalIntegrable g MeasureTheory.volume 0 x := hg.intervalIntegrable_of_Icc hx
  have hi' := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=f) (f':=g) (by simpa [uIcc_of_le hx] using hf) hi
  rw [←hi']
  apply (intervalIntegral.abs_integral_le_integral_abs hx).trans
  apply (intervalIntegral.integral_mono_on hx hi.norm ((continuous_const.mul (continuous_id.pow k)).intervalIntegrable _ _) hb).trans_eq
  change (∫ u in (0:ℝ)..x,K*u^k)=_
  rw [intervalIntegral.integral_const_mul,integral_pow]
  simp;ring
lemma atanD (n:ℕ) (x:ℝ) : HasDerivAt (fun t:ℝ=>Real.arctan t-oddApprox (-1) n t)
    ((-1*x^2)^n/(1+x^2)) x := by
  apply ((Real.hasDerivAt_arctan x).sub (odd_deriv (-1) n x)).congr_deriv
  have e:=diff_geom (c:=-1) (x:=x) n (by nlinarith [sq_nonneg x])
  simpa only [neg_one_mul,sub_neg_eq_add,one_div] using e
theorem atanApprox (n:ℕ) (x:ℝ) : 
    |Real.arctan x-oddApprox (-1) n x|≤|x|^(2*n+1)/(2*n+1) := by
  have pos (y:ℝ) (hy:0≤y) : |Real.arctan y-oddApprox (-1) n y| ≤ y^(2*n+1)/(2*n+1) := by
    let g:=fun t:ℝ=>(-1*t^2)^n/(1+t^2)
    have cg:Continuous g := Continuous.div (by fun_prop) (by fun_prop) (fun t=>by positivity)
    have h := coeff_est (f:=fun t:ℝ=>Real.arctan t-oddApprox (-1) n t) (g:=g)
      hy (K:=1) (by norm_num) (2*n) (fun t _=>atanD n t) cg.continuousOn (by
        intro t ht; dsimp [g]
        rw [abs_div,abs_pow,abs_mul];simp only [abs_neg,abs_one,one_mul]
        rw [abs_of_nonneg (sq_nonneg t),abs_of_pos (by positivity : (0:ℝ)<1+t^2),←pow_mul]
        exact div_le_self (pow_nonneg ht.1 _) (by nlinarith [sq_nonneg t]))
    simpa [odd_zero] using h
  rcases le_total 0 x with h|h
  · simpa only [abs_of_nonneg h] using pos x h
  · have v:=pos (-x) (by linarith)
    rw [Real.arctan_neg,odd_neg,neg_sub_neg,abs_sub_comm] at v
    rwa [abs_of_nonpos h]
theorem atan15 (x:ℝ) (h:|x|≤167/500) : |Real.arctan x-oddApprox (-1) 16 x|≤1/10^17 := by
  exact (atanApprox 16 x).trans (calc
    _ ≤ (167/500:ℝ)^(2*16+1)/(2*16+1) := by norm_cast;exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) h _) (by norm_num)
    _ ≤ _ := by norm_num)
#print axioms atan15
def logGauge (t:ℝ) := (Real.log (1+t)-Real.log (1-t))/2
lemma logGauge_neg (t:ℝ) : logGauge (-t) = -logGauge t := by simp [logGauge,sub_eq_add_neg];ring
lemma logD (n:ℕ) (t:ℝ) (h:|t|<1) : HasDerivAt (fun x:ℝ=> logGauge x-oddApprox 1 n x)
    ((t^2)^n/(1-t^2)) t := by
  have hh:=abs_lt.mp h
  have a:1+t≠0:=by linarith
  have b:1-t≠0:=by linarith
  have c:1-t^2≠0:=by nlinarith [mul_pos (show 0<1+t by linarith) (show 0<1-t by linarith)]
  have d1:=((hasDerivAt_const t (1:ℝ)).add (hasDerivAt_id t)).log a
  have d2:=((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).log b
  have dg:HasDerivAt logGauge (1/(1-t^2)) t := by
    apply ((d1.sub d2).div_const 2).congr_deriv
    simp;field_simp;ring
  apply (dg.sub (odd_deriv 1 n t)).congr_deriv
  simpa only [one_mul] using (diff_geom (c:=1) (x:=t) n (by simpa only [one_mul] using c))
theorem log14 (x:ℝ) (hx:|x|≤201/1000) :
    |2*logGauge x-2*oddApprox 1 14 x|≤1/10^20 := by
  have pos (y:ℝ) (hy:0≤y) (hu:y≤201/1000):
      |logGauge y-oddApprox 1 14 y| ≤ 2*y^29/29 := by
    let g:=fun t:ℝ=>(t^2)^14/(1-t^2)
    have sqb (t:ℝ) (ht:t∈Icc 0 y) : t^2 ≤ (201/1000:ℝ)^2 :=
      pow_le_pow_left₀ ht.1 (ht.2.trans hu) _
    have c:ContinuousOn g (Icc 0 y) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) (fun t ht=>by nlinarith [sqb t ht])
    have h:=coeff_est (f:=fun t:ℝ=>logGauge t-oddApprox 1 14 t) (g:=g) hy (K:=2) (by norm_num)
      28 (fun t ht=>logD 14 t (by rw [abs_of_nonneg ht.1];linarith [ht.2])) c (by
        intro t ht;dsimp [g]
        rw [abs_of_nonneg (div_nonneg (by positivity) (by nlinarith [sqb t ht])),←pow_mul]
        apply (div_le_iff₀ (by nlinarith [sqb t ht])).mpr
        calc
          t^(2*14) ≤ t^28*(2*(1-t^2)) := le_mul_of_one_le_right (pow_nonneg ht.1 _) (by nlinarith [sqb t ht])
          _ = _ := by ring)
    norm_num [logGauge,odd_zero] at h ⊢
    exact h
  have b : |logGauge x-oddApprox 1 14 x|≤2*|x|^29/29 := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h] at hx ⊢
      exact pos x h hx
    · rw [abs_of_nonpos h] at hx ⊢
      have p:=pos (-x) (by linarith) hx
      rwa [logGauge_neg,odd_neg,neg_sub_neg,abs_sub_comm] at p
  rw [←mul_sub,abs_mul];norm_num1
  have B:=pow_le_pow_left₀ (abs_nonneg x) hx 29
  norm_num1 at B
  linarith
#print axioms log14
def rlog (m:ℝ) := (m-1)/(m+1)
lemma log_reduced {m:ℝ} (hl:3/4≤m) (hu:m≤3/2) :
    |Real.log m-2*oddApprox 1 14 (rlog m)|≤1/10^20 := by
  have hp:0<m := by linarith
  have hd:0<m+1:=by linarith
  have hz: |rlog m|≤201/1000 := by
    rw [rlog,abs_le];constructor
    · apply (le_div_iff₀ hd).mpr;linarith
    · apply (div_le_iff₀ hd).mpr;linarith
  have he:2*logGauge (rlog m) = Real.log m := by
    have hplus:0<1+rlog m:=by linarith [(abs_le.mp hz).1]
    have hminus:0<1-rlog m:=by linarith [(abs_le.mp hz).2]
    have r : (1+rlog m)/(1-rlog m) = m := by
      apply (div_eq_iff hminus.ne').mpr
      unfold rlog;field_simp;ring
    rw [logGauge,show 2*((Real.log (1+rlog m)-Real.log (1-rlog m))/2)=
      Real.log (1+rlog m)-Real.log (1-rlog m) by ring,← Real.log_div hplus.ne' hminus.ne',r]
  rw [←he]
  exact log14 _ hz
lemma log_scaled {m:ℝ} (hl:3/4≤m) (hu:m≤3/2) (k:ℤ) :
    |Real.log (m*2^k)-((k:ℝ)*Real.log 2+2*oddApprox 1 14 (rlog m))| ≤ 1/10^20 := by
  have hp:0<m := by linarith
  rw [Real.log_mul hp.ne' (by positivity),Real.log_zpow]
  convert log_reduced hl hu using 2 <;> ring
def atanCore (q:ℝ) := if q≤1/4 then oddApprox (-1) 16 q else
    Real.arctan (1/2)+oddApprox (-1) 16 ((q-1/2)/(1+q/2))
theorem atan_reduced {q:ℝ} (hl:0≤q) (hu:q≤1): |Real.arctan q-atanCore q|≤1/10^17 := by
  unfold atanCore
  split_ifs with hs
  · exact atan15 q (by rw [abs_of_nonneg hl];linarith)
  · let z:ℝ:=(q-1/2)/(1+q/2)
    have hd:0<1+q/2 := by linarith
    have hz:|z|≤167/500 := by
      rw [abs_le];constructor
      · apply (le_div_iff₀ hd).mpr;linarith
      · apply (div_le_iff₀ hd).mpr;linarith
    have e:= Real.arctan_add (x:=q) (y:=-(1/2)) (by linarith : q * -(1/2)<1)
    rw [Real.arctan_neg] at e
    have qz : (q + -(1/2))/(1-q* -(1/2))=z := by unfold z;ring_nf
    rw [qz] at e
    change |Real.arctan q-(Real.arctan (1/2)+oddApprox (-1) 16 z)| ≤ _
    rw [show Real.arctan q-(Real.arctan (1/2)+oddApprox (-1) 16 z)=
      Real.arctan z-oddApprox (-1) 16 z by linarith]
    exact atan15 z hz
theorem atan_scaled {v:ℝ} (hv:0≤v) :
    |Real.arctan v-(if v≤1 then atanCore v else Real.pi/2-atanCore v⁻¹)|≤1/10^17 := by
  split_ifs with h
  · exact atan_reduced hv h
  · have hp : 0<v:=by linarith
    have hi := Real.arctan_inv_of_pos hp
    have ha := atan_reduced (inv_pos.mpr hp).le (by apply (inv_le_one₀ hp).mpr;linarith)
    have eq : Real.arctan v-(Real.pi/2-atanCore v⁻¹) = -(Real.arctan v⁻¹-atanCore v⁻¹) := by linarith
    rw [eq,abs_neg];exact ha
theorem exp_scaled (v:ℝ) (k:ℤ) (h:|v-k*Real.log 2|≤7/20) :
    |Real.exp v-2^k*(∑ i∈range 18,(v-k*Real.log 2)^i/(i.factorial:ℝ))|≤(2:ℝ)^k/10^22 := by
  have fac : Real.exp v = (2:ℝ)^k * Real.exp (v-k*Real.log 2) := by
    calc
      _ = Real.exp (k*Real.log 2+(v-k*Real.log 2)) := by congr 1;ring
      _ = _ := by rw [Real.exp_add,←Real.log_zpow,Real.exp_log (by positivity)]
  rw [fac,←mul_sub,abs_mul,abs_of_pos (by positivity:(0:ℝ)<2^k)]
  have e:=mul_le_mul_of_nonneg_left (exp17 _ h) (by positivity:(0:ℝ)≤2^k)
  linarith
#print axioms atan_scaled
#print axioms log_scaled
#print axioms exp_scaled
set_option maxRecDepth 16000 in
lemma pi_rational : |Real.pi-314159265358979323846/10^20| ≤ 1/10^20 := by
  have ha:=atanApprox 20 (1/5)
  have hb:=atanApprox 8 (1/239)
  have eq := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  rw [←one_div,←one_div] at eq
  norm_num [oddApprox,Finset.sum_range_succ] at ha hb
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hb).1,(abs_le.mp hb).2]
set_option maxRecDepth 16000 in
lemma atan_half_rational : |Real.arctan (1/2)-46364760900080611621/10^20| ≤ 1/10^20 := by
  have h:=atanApprox 34 (1/2)
  norm_num [oddApprox,Finset.sum_range_succ] at h
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]
set_option maxRecDepth 16000 in
lemma log_two_rational : |Real.log 2-69314718055994530942/10^20| ≤ 1/10^20 := by
  have t : |(2⁻¹ : ℝ)| = 2⁻¹ := by rw [abs_of_pos]; norm_num
  have z := Real.abs_log_sub_add_sum_range_le (show |(2⁻¹ : ℝ)| < 1 by rw [t]; norm_num) 75
  rw [t] at z
  norm_num1 at z
  rw [one_div (2 : ℝ), log_inv] at z
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp z).1,(abs_le.mp z).2]
lemma normG_rational : |1/Real.sqrt (2*Real.pi)-39894228040143267794/10^20| ≤ 1/10^20 := by
  have hv:=abs_le.mp pi_rational
  let w:=1/Real.sqrt (2*Real.pi)
  have hp:0<2*Real.pi:=by positivity
  have h : 2*Real.pi*w^2=1 := by dsimp [w];rw [div_pow,Real.sq_sqrt hp.le];field_simp
  have hw:0<w:=by dsimp [w];positivity
  have lo:39894228040143267793/10^20≤w := by
    by_contra! contra
    have hs:=sq_lt_sq' (by linarith : -(39894228040143267793/10^20:ℝ)<w) contra
    have hm:=mul_lt_mul_of_pos_left hs hp
    nlinarith [hv.2]
  have hi:w≤39894228040143267795/10^20 := by
    by_contra! contra
    have hs:=sq_lt_sq' (by linarith : -w<(39894228040143267795/10^20:ℝ)) contra
    have hm:=mul_lt_mul_of_pos_left hs hp
    nlinarith [hv.1]
  change |w-_|≤_
  exact abs_le.mpr ⟨by linarith,by linarith⟩
#print axioms pi_rational
#print axioms atan_half_rational
#print axioms log_two_rational
#print axioms normG_rational
#print axioms exp17
#print axioms odd_deriv
#print axioms coeff_est
end
end A344388.Scalar
namespace A344388.Fixed
def encl (S:ℤ) (a:Box) (x:ℝ) : Prop := (a.lo:ℝ)≤S*x ∧ S*x≤(a.hi:ℝ)
lemma downInt (a d:ℤ) (hd:0<d) : (a/d)*d≤a := Int.ediv_mul_le _ hd.ne'
lemma upInt (a d:ℤ) (hd:0<d) : a≤up a d*d := by
  have:=downInt (-a) d hd;unfold up;linarith
lemma exact_encl (S n:ℤ): encl S (exactInt S n) n := by simp [encl,exactInt]
lemma rat_encl (S a b:ℤ) (hb:0<b): encl S (rat S a b) ((a:ℝ)/b) := by
  have l:(↑(S*a/b):ℝ)*b≤S*a:=by exact_mod_cast downInt (S*a) b hb
  have u:(S:ℝ)*a≤(up (S*a) b:ℝ)*b:=by exact_mod_cast upInt (S*a) b hb
  have bpos:(0:ℝ)<b:=by exact_mod_cast hb
  unfold encl rat;dsimp only
  rw [←mul_div_assoc];exact ⟨(le_div_iff₀ bpos).mpr l,(div_le_iff₀ bpos).mpr u⟩
lemma add_encl {S:ℤ} {a b:Box} {x y:ℝ} (hx:encl S a x) (hy:encl S b y):
    encl S (add a b) (x+y) := by
  simp only [encl,add,Int.cast_add,mul_add]; exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩
lemma neg_encl {S:ℤ} {a:Box} {x:ℝ} (hi:encl S a x) : encl S (neg a) (-x) := by
  simp only [encl,neg,Int.cast_neg,mul_neg,neg_le_neg_iff];exact ⟨hi.2,hi.1⟩
lemma sub_encl {S:ℤ} {a b:Box} {x y:ℝ} (hx:encl S a x) (hy:encl S b y):
    encl S (sub a b) (x-y) := add_encl hx (neg_encl hy)
lemma lineLower {L l x u c:ℝ} (h:l≤x) (h':x≤u) (g:L≤l*c) (g':L≤u*c): L≤x*c := by
  rcases le_total 0 c with v|v
  · exact g.trans (mul_le_mul_of_nonneg_right h v)
  · exact g'.trans (mul_le_mul_of_nonpos_right h' v)
lemma lineUpper {U l x u c:ℝ} (h:l≤x) (h':x≤u) (g:l*c≤U) (g':u*c≤U): x*c≤U := by
  rcases le_total 0 c with v|v
  · exact (mul_le_mul_of_nonneg_right h' v).trans g'
  · exact (mul_le_mul_of_nonpos_right h v).trans g
theorem mult_encl {S:ℤ} (hS:0<S) {a b:Box} {x y:ℝ} (hx:encl S a x) (hy:encl S b y):
    encl S (mult S a b) (x*y) := by
  let L:=min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))
  let U:=max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))
  have eo (m n p q:ℤ) : (min (min m n) (min p q)≤m ∧ min (min m n) (min p q)≤n ∧
      min (min m n) (min p q)≤p ∧ min (min m n) (min p q)≤q) ∧
      (m≤max (max m n) (max p q) ∧ n≤max (max m n) (max p q) ∧
       p≤max (max m n) (max p q) ∧ q≤max (max m n) (max p q)) := by simp
  obtain ⟨⟨l1,l2,l3,l4⟩,⟨u1,u2,u3,u4⟩⟩:=eo (a.lo*b.lo) (a.lo*b.hi) (a.hi*b.lo) (a.hi*b.hi)
  have coreL : (L:ℝ)≤(S*x)*(S*y) := by
    apply lineLower hx.1 hx.2
    · rw [mul_comm]; apply lineLower hy.1 hy.2 <;> rw [mul_comm] <;> exact_mod_cast (by first|exact l1|exact l2)
    · rw [mul_comm]; apply lineLower hy.1 hy.2 <;> rw [mul_comm] <;> exact_mod_cast (by first|exact l3|exact l4)
  have coreU : (S*x)*(S*y)≤(U:ℝ) := by
    apply lineUpper hx.1 hx.2
    · rw [mul_comm]; apply lineUpper hy.1 hy.2 <;> rw [mul_comm] <;> exact_mod_cast (by first|exact u1|exact u2)
    · rw [mul_comm]; apply lineUpper hy.1 hy.2 <;> rw [mul_comm] <;> exact_mod_cast (by first|exact u3|exact u4)
  have ld : (↑(L/S):ℝ)*S≤L:=by exact_mod_cast downInt L S hS
  have ud : (U:ℝ)≤(up U S:ℝ)*S:=by exact_mod_cast upInt U S hS
  have sp:(0:ℝ)<S:=by exact_mod_cast hS
  change (↑(L/S):ℝ)≤S*(x*y) ∧ S*(x*y)≤(up U S:ℝ)
  constructor
  · apply le_of_mul_le_mul_right _ sp
    nlinarith
  · apply le_of_mul_le_mul_right _ sp
    nlinarith
theorem invPos_encl {S:ℤ} (hS:0<S) {a:Box} {x:ℝ} (hx:encl S a x) (hl:0<a.lo):
    encl S (invPos S a) x⁻¹ := by
  have sp:(0:ℝ)<S:=by exact_mod_cast hS
  have l:(0:ℝ)<a.lo:=by exact_mod_cast hl
  have h:(0:ℝ)<a.hi:=lt_of_lt_of_le (l.trans_le hx.1) hx.2
  have hh:0<a.hi:=by exact_mod_cast h
  have xp:0<x:=pos_of_mul_pos_right (l.trans_le hx.1) sp.le
  have dl:(↑(S^2/a.hi):ℝ)*a.hi ≤ (S:ℝ)^2 := by exact_mod_cast downInt (S^(2:ℕ)) a.hi hh
  have dh:(S:ℝ)^2 ≤ (up (S^2) a.lo:ℝ)*a.lo := by exact_mod_cast upInt (S^(2:ℕ)) a.lo hl
  change (↑(S^2/a.hi):ℝ)≤S*x⁻¹ ∧ S*x⁻¹≤(up (S^2) a.lo:ℝ)
  rw [←div_eq_mul_inv]
  constructor
  · apply (le_div_iff₀ xp).mpr
    have w:0≤S^2/a.hi:=Int.ediv_nonneg (sq_nonneg _) hh.le
    have wr:(0:ℝ)≤(S^2/a.hi:ℤ):=by exact_mod_cast w
    have e:=mul_le_mul_of_nonneg_left hx.2 wr
    apply le_of_mul_le_mul_right _ sp
    nlinarith
  · apply (div_le_iff₀ xp).mpr
    have wr:0≤(up (S^2) a.lo:ℝ):=by by_contra! v;nlinarith [mul_neg_of_neg_of_pos v l,sq_nonneg (S:ℝ)]
    have e:=mul_le_mul_of_nonneg_left hx.1 wr
    apply le_of_mul_le_mul_right _ sp
    nlinarith
theorem divPos_encl {S:ℤ} (hS:0<S) {a b:Box} {x y:ℝ} (hx:encl S a x) (hy:encl S b y)
    (hb:0<b.lo):encl S (divPos S a b) (x/y) := mult_encl hS hx (invPos_encl hS hy hb)
#print axioms mult_encl
#print axioms divPos_encl
end A344388.Fixed
namespace A344388.Fixed
open Finset A344388.Scalar
noncomputable section
theorem horner_sound {S:ℤ} (hS:0<S) {b:Box} {x:ℝ} (hb:encl S b x)
    (c:ℕ→Box) (f:ℕ→ℝ) (hc:∀j,encl S (c j) (f j)) (n j:ℕ):
    encl S (horner S b c n j) (∑ i∈range n,f (j+i)*x^i) := by
  induction n generalizing j with
  | zero => simpa [horner] using exact_encl S 0
  | succ n ih =>
    have e:=add_encl (hc j) (mult_encl hS hb (ih (j+1)))
    rw [sum_range_succ']
    simp only [horner,Nat.add_zero,pow_zero,mul_one]
    convert e using 1
    rw [mul_sum,add_comm]
    congr 1
    apply sum_congr rfl;intro i hi; rw [pow_succ,show j+(i+1)=j+1+i by omega];ring
theorem expCore_sound {S:ℤ} (hS:0<S) {b:Box} {x:ℝ} (hb:encl S b x):
    encl S (expCore S b) (∑ i∈range 18,x^i/(i.factorial:ℝ)) := by
  have h:=horner_sound hS hb (fun j=>rat S 1 j.factorial) (fun j=>1/(j.factorial:ℝ))
      (fun j=> by simpa using rat_encl S 1 (j.factorial:ℤ) (by exact_mod_cast Nat.factorial_pos j)) 18 0 
  simpa [expCore,div_eq_inv_mul] using h
theorem oddCore_sound {S:ℤ} (hS:0<S) {b:Box} {x:ℝ} (hb:encl S b x) (negTerm:Bool) (n:ℕ):
    encl S (oddCore S b negTerm n) (oddApprox (if negTerm then -1 else 1) n x) := by
  let c:ℝ:=if negTerm then -1 else 1
  have hh:=mult_encl hS hb hb
  have hq : encl S (if negTerm then neg (mult S b b) else mult S b b) (c*x^2) := by
    cases negTerm <;> simp [c,pow_two] <;> (first|exact hh|exact neg_encl hh)
  have h := horner_sound hS hq (fun j=>rat S 1 (2*(j:ℤ)+1)) (fun j=>1/(2*(j:ℝ)+1))
    (fun j=>by push_cast; simpa using rat_encl S 1 (2*(j:ℤ)+1) (by omega)) n 0
  have e:=mult_encl hS hb h
  unfold oddCore
  apply (show _ = x*(∑ i∈range n,(1/(2*(↑(0+i):ℝ)+1))*(c*x^2)^i) from ?_) ▸ e
  rw [oddApprox,mul_sum]
  apply sum_congr rfl;intro i hi
  cases negTerm <;> simp [Nat.cast_add,Nat.cast_mul,mul_pow,←pow_mul,pow_succ,c] <;> ring
theorem withError_sound {S:ℤ} (hS:0<S) {b:Box} {x y:ℝ} (hb:encl S b x) {n d:ℤ}
    (hd:0<d) (he:|y-x|≤(n:ℝ)/d):encl S (withError S b n d) y := by
  have eps: (S:ℝ)*(n/d) ≤ ↑(up (S*n) d) := (rat_encl S n d hd).2
  have s:(0:ℝ)≤S:=by exact_mod_cast hS.le
  have l:=mul_le_mul_of_nonneg_left (abs_le.mp he).1 s
  have u:=mul_le_mul_of_nonneg_left (abs_le.mp he).2 s
  simp only [encl,withError,widen,Int.cast_add,Int.cast_sub]
  constructor <;> linarith [hb.1,hb.2]
theorem eb_sound {S:ℤ} (hS:0<S) {b:Box} {x:ℝ} (hb:encl S b x) (small:|x|≤7/20):
    encl S (eb S b) (Real.exp x) := by
  apply withError_sound hS (expCore_sound hS hb) (by norm_num)
  norm_num at *;exact (by convert exp17 x small using 1 <;> norm_num)
theorem ab_sound {S:ℤ} (hS:0<S) {b:Box} {x:ℝ} (hb:encl S b x) (small:|x|≤167/500):
    encl S (ab S b) (Real.arctan x) := by
  apply withError_sound hS (oddCore_sound hS hb true 16) (by norm_num)
  norm_num at *;exact (by convert atan15 x small using 1 <;> norm_num)
#print axioms eb_sound
#print axioms ab_sound
end
end A344388.Fixed
namespace A344388.Fixed
open A344388.Scalar
lemma bConst_sound {S a:ℤ} (hS:0<S) {x:ℝ} (h:|x-(a:ℝ)/10^20|≤1/10^20):encl S (bConst S a) x:=by
  apply withError_sound hS (rat_encl S a (10^20) (by norm_num)) (by norm_num)
  norm_num at h ⊢; exact h
lemma logTwo_sound {S:ℤ} (hS:0<S):encl S (logTwo S) (Real.log 2):=bConst_sound hS (by simpa using log_two_rational)
lemma piB_sound {S:ℤ} (hS:0<S):encl S (piB S) Real.pi:=bConst_sound hS (by simpa using pi_rational)
lemma atanHalf_sound {S:ℤ} (hS:0<S):encl S (atanHalf S) (Real.arctan (1/2)):=bConst_sound hS (by simpa using atan_half_rational)
lemma phiB_sound {S:ℤ} (hS:0<S):encl S (phiB S) (1/Real.sqrt (2*Real.pi)):=bConst_sound hS (by simpa using normG_rational)
lemma pow2B_sound (S k:ℤ) : encl S (pow2B S k) ((2:ℝ)^k) := by
  cases k with
  | ofNat n => simpa [pow2B] using exact_encl S ((2:ℤ)^n)
  | negSucc n =>
    have h:=rat_encl S 1 ((2:ℤ)^(n+1)) (by positivity)
    simpa [pow2B,zpow_negSucc,one_div] using h
lemma memberRat_sound {S l h d:ℤ} {b:Box} {x:ℝ} (hs:0<S) (hd:0<d) (hx:encl S b x)
    (c:memberRat S b l h d=true) : (l:ℝ)/d≤x ∧ x≤(h:ℝ)/d := by
  have ⟨cl,cu⟩:l*S≤b.lo*d ∧ b.hi*d≤h*S:=by simpa [memberRat] using c
  have lo:(l:ℝ)*S≤(b.lo:ℝ)*d:=by exact_mod_cast cl
  have hi:(b.hi:ℝ)*d≤(h:ℝ)*S:=by exact_mod_cast cu
  have sp:(0:ℝ)<S:=by exact_mod_cast hs
  have dp:(0:ℝ)<d:=by exact_mod_cast hd
  have e:=mul_le_mul_of_nonneg_right hx.1 dp.le
  have f:=mul_le_mul_of_nonneg_right hx.2 dp.le
  constructor
  · apply (div_le_iff₀ dp).mpr
    apply le_of_mul_le_mul_right _ sp;nlinarith
  · apply (le_div_iff₀ dp).mpr
    apply le_of_mul_le_mul_right _ sp;nlinarith
lemma within_sound {S n d:ℤ} {b:Box} {x:ℝ} (hs:0<S) (hd:0<d) (hx:encl S b x)
    (h:within S b n d = true): |x|≤(n:ℝ)/d := by
  have hc:memberRat S b (-n) n d = true := by simpa [memberRat,within] using h
  obtain ⟨l,u⟩:=memberRat_sound hs hd hx hc
  rw [abs_le];exact ⟨by simpa [neg_div] using l,u⟩
lemma eRange_sound {S:ℤ} (hS:0<S) {b:Box} {v:ℝ} (hb:encl S b v) (k:ℤ)
    (check:within S (eReduced S b k) 7 20 = true) : encl S (eRange S b k) (Real.exp v) := by
  have hu : encl S (eReduced S b k) (v-k*Real.log 2) := sub_encl hb (mult_encl hS (exact_encl S k) (logTwo_sound hS))
  have h := mult_encl hS (pow2B_sound S k) (eb_sound hS hu (by simpa using within_sound hS (by norm_num) hu check))
  have fac:Real.exp v=(2:ℝ)^k*Real.exp (v-k*Real.log 2):=by
    calc
      _ = Real.exp (k*Real.log 2+(v-k*Real.log 2)) := by congr 1;ring
      _ = _ := by rw [Real.exp_add];congr 1;rw [←Real.log_zpow,Real.exp_log (by positivity)]
  rw [fac];exact h
theorem Qscale_pos:0<Qscale:=by decide +kernel
theorem actual_mesh_exp {j k l h:ℤ} 
    (a: within Qscale (eReduced Qscale (rat Qscale j 128) k) 7 20 =true)
    (b: memberRat Qscale (eRange Qscale (rat Qscale j 128) k) l h (10^17)=true) :
    (l:ℝ)/10^17≤Real.exp ((j:ℝ)/128) ∧ Real.exp ((j:ℝ)/128)≤(h:ℝ)/10^17 := by
  have q:=eRange_sound Qscale_pos (rat_encl Qscale j 128 (by decide)) k a
  have e:=memberRat_sound Qscale_pos (by decide) q b
  exact_mod_cast e
theorem mesh_exp_m400 : (4393693362340741:ℝ)/10^17≤Real.exp (-400/128) ∧ Real.exp (-400/128)≤4393693362340742/10^17 := by
  convert actual_mesh_exp (j:= -400) (k:= -5) (l:=4393693362340741) (h:=4393693362340742) (by decide +kernel) (by decide +kernel) using 1 <;> norm_num
theorem mesh_exp_370 : (1800455893510182945:ℝ)/10^17≤Real.exp (370/128) ∧ Real.exp (370/128)≤1800455893510182946/10^17 := by
  exact actual_mesh_exp (j:=370) (k:=4) (l:=1800455893510182945) (h:=1800455893510182946) (by decide +kernel) (by decide +kernel)
#print axioms mesh_exp_m400
#print axioms mesh_exp_370
end A344388.Fixed
namespace A344388.Fixed
open A344388.Scalar
lemma half_enc (S:ℤ):encl S (half S) (1/2:ℝ):=by simpa [half] using rat_encl S 1 2 (by decide)
lemma one_enc (S:ℤ):encl S (one S) (1:ℝ):=by simpa [one] using exact_encl S 1
lemma atan_center (u:ℝ) (hu:0≤u):
    Real.arctan u=Real.arctan (1/2)+Real.arctan ((u-1/2)/(1+u/2)) := by
  have e:=Real.arctan_add (x:=u) (y:=-(1/2)) (by linarith)
  rw [Real.arctan_neg] at e
  have g:(u+ -(1/2))/(1-u* -(1/2))=(u-1/2)/(1+u/2):=by ring_nf
  rw [g] at e;linarith
theorem fullA_sound {S:ℤ} (hs:0<S) (b:Box) {v:ℝ} (hv:encl S b v) (hpos:0≤v) (flip shift:Bool)
    (hp:flip=true → 0<b.lo)
    (hd:shift=true → 0<(add (one S) (mult S (invArg S b flip) (half S))).lo)
    (hc:within S (reduceA S (invArg S b flip) shift) 167 500=true):
    encl S (fullA S b flip shift) (Real.arctan v) := by
  let u:ℝ:=if flip then v⁻¹ else v
  let U:=invArg S b flip
  have he:encl S U u:=by
    cases flip <;> (first|exact hv|exact invPos_encl hs hv (hp rfl))
  have hu:0≤u:=by cases flip <;> simp [u,hpos,inv_nonneg]
  let r:=reduceA S U shift
  let ar:=if shift then add (atanHalf S) (ab S r) else ab S r
  have heA:encl S ar (Real.arctan u):=by
    cases shift with
    | false => exact ab_sound hs he (by simpa [reduceA,U] using within_sound hs (by decide) he hc)
    | true =>
      have hQ:=divPos_encl hs (sub_encl he (half_enc S)) (add_encl (one_enc S) (mult_encl hs he (half_enc S))) (hd rfl)
      have e:encl S r ((u-1/2)/(1+u/2)):=by convert hQ using 1 <;> first | rfl | ring
      have hsmall:=within_sound hs (by decide) e hc
      rw [atan_center u hu]
      exact add_encl (atanHalf_sound hs) (ab_sound hs e (by simpa using hsmall))
  cases flip with
  | false => exact heA
  | true =>
    have sp:(0:ℝ)≤S:=by exact_mod_cast hs.le
    have bl:(0:ℝ)<b.lo:=by exact_mod_cast hp rfl
    have pv:=pos_of_mul_pos_right (bl.trans_le hv.1) sp
    have hl:=sub_encl (mult_encl hs (half_enc S) (piB_sound hs)) heA
    have uinv:u=v⁻¹:=rfl
    rw [uinv,Real.arctan_inv_of_pos pv] at hl
    convert hl using 1 <;> first | rfl | ring
lemma log_gauge_eq (m:ℝ) (hm:0<m):2*logGauge (rlog m)=Real.log m := by
  have den:0<m+1:=by linarith
  have hp: 0<1+rlog m := by unfold rlog; apply (div_lt_div_iff_of_pos_right den).mp;field_simp;linarith
  have hq: 0<1-rlog m := by unfold rlog; apply (div_lt_div_iff_of_pos_right den).mp;field_simp;linarith
  rw [logGauge,show 2*((Real.log (1+rlog m)-Real.log (1-rlog m))/2)=
    Real.log (1+rlog m)-Real.log (1-rlog m) by ring,←Real.log_div hp.ne' hq.ne']
  apply congrArg Real.log
  apply (div_eq_iff hq.ne').mpr;unfold rlog;field_simp;ring
theorem fullL_sound {S:ℤ} (hs:0<S) (b:Box) {v:ℝ} (hb:encl S b v) (hv:0<v) (k:ℤ)
    (hd:0<(add (logM S b k) (one S)).lo)
    (hc:within S (logR S (logM S b k)) 201 1000=true):
    encl S (fullL S b k) (Real.log v) := by
  let m:=v*(2:ℝ)^(-k)
  have hm:0<m:=by dsimp [m];positivity
  have hM:=mult_encl hs hb (pow2B_sound S (-k))
  have hz:encl S (logR S (logM S b k)) (rlog m):=
    divPos_encl hs (sub_encl hM (one_enc S)) (add_encl hM (one_enc S)) hd
  have hA:=mult_encl hs (exact_encl S 2) (oddCore_sound hs hz false 14)
  have hE := log14 (rlog m) (by simpa using within_sound hs (by decide) hz hc)
  rw [log_gauge_eq m hm] at hE
  have e:encl S (withError S (mult S (two S) (oddCore S (logR S (logM S b k)) false 14)) 1 (10^20)) (Real.log m):=by
    apply withError_sound hs hA (by norm_num)
    norm_num at hE ⊢;exact hE
  have w := add_encl (mult_encl hs (exact_encl S k) (logTwo_sound hs)) e
  have l:Real.log m=Real.log v+(-k:ℤ)*Real.log 2:=by
    dsimp only [m];rw [Real.log_mul hv.ne' (by positivity),Real.log_zpow]
  rw [l] at w
  convert w using 1 <;> first | rfl | (push_cast;ring)
#print axioms fullA_sound
#print axioms fullL_sound
end A344388.Fixed
namespace A344388.Fixed
open A344388.Scalar
def cert (S:ℤ) (b:Checked) (x:ℝ):Prop:=b.ok=true → encl S b.box x
theorem sure_sound {S:ℤ} {b:Box} {x:ℝ} (h:encl S b x):cert S (sure b) x:=fun _=>h
lemma addC_sound {S:ℤ} {a b:Checked} {x y:ℝ} (A:cert S a x) (B:cert S b y):
    cert S (addC a b) (x+y):=by intro h;rcases Bool.and_eq_true_iff.mp h with ⟨a,b⟩;exact add_encl (A a) (B b)
lemma negC_sound {S:ℤ} {a:Checked} {x:ℝ} (A:cert S a x):cert S (negC a) (-x):=fun v=>neg_encl (A v)
lemma subC_sound {S:ℤ} {a b:Checked} {x y:ℝ} (A:cert S a x) (B:cert S b y):
    cert S (subC a b) (x-y):=addC_sound A (negC_sound B)
lemma multC_sound {S:ℤ} (hs:0<S) {a b:Checked} {x y:ℝ} (A:cert S a x) (B:cert S b y):
    cert S (multC S a b) (x*y):=by intro h;rcases Bool.and_eq_true_iff.mp h with ⟨a,b⟩;exact mult_encl hs (A a) (B b)
lemma divC_sound {S:ℤ} (hs:0<S) {a b:Checked} {x y:ℝ} (A:cert S a x) (B:cert S b y):
    cert S (divC S a b) (x/y):=by
  intro h;rcases Bool.and_eq_true_iff.mp h with ⟨p,q⟩;rcases Bool.and_eq_true_iff.mp p with ⟨a,b⟩
  exact divPos_encl hs (A a) (B b) (of_decide_eq_true q)
theorem expC_sound {S:ℤ} (hs:0<S) {a:Checked} {x:ℝ} (A:cert S a x):
    cert S (expC S a) (Real.exp x):=by
  intro h;rcases Bool.and_eq_true_iff.mp h with ⟨p,q⟩;exact eRange_sound hs (A p) _ q
theorem lnC_sound {S:ℤ} (hs:0<S) {a:Checked} {x:ℝ} (A:cert S a x):
    cert S (lnC S a) (Real.log x):=by
  intro h; obtain ⟨h1,r⟩:=Bool.and_eq_true_iff.mp h;obtain ⟨h2,d⟩:=Bool.and_eq_true_iff.mp h1
  obtain ⟨h3,p⟩:=Bool.and_eq_true_iff.mp h2
  have v:=A h3
  have hp:=of_decide_eq_true p
  have xl:(0:ℝ)<a.box.lo:=by exact_mod_cast hp
  have sp:(0:ℝ)≤S:=by exact_mod_cast hs.le
  exact fullL_sound hs a.box v (pos_of_mul_pos_right (xl.trans_le v.1) sp) _ (of_decide_eq_true d) r
theorem atanC_sound {S:ℤ} (hs:0<S) {a:Checked} {x:ℝ} (A:cert S a x):
    cert S (atanC S a) (Real.arctan x):=by
  intro h
  let fl:=decide (S<a.box.lo);let u:=invArg S a.box fl;let sh:=decide (S<4*u.hi)
  change (a.ok && decide (0≤a.box.lo) && (!fl || decide (0<a.box.lo)) &&
    (!sh || decide (0<(add (one S) (mult S u (half S))).lo)) &&
    within S (reduceA S u sh) 167 500)=true at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h0,hp⟩,d1⟩,d2⟩,r⟩:=h
  have v:=A h0
  have l:(0:ℝ)≤a.box.lo:=by exact_mod_cast of_decide_eq_true hp
  have sp:(0:ℝ)<S:=by exact_mod_cast hs
  apply fullA_sound hs a.box v (nonneg_of_mul_nonneg_right (l.trans v.1) sp) fl sh _ _ r
  · intro e;simpa [e] using d1
  · intro e;simpa [e] using d2
#print axioms atanC_sound
#print axioms lnC_sound
#print axioms expC_sound
end A344388.Fixed
namespace A344388.High
noncomputable section
def cl {α : Type} [Field α] (x : α) : List ℤ → α × α
  | [] => (0,0)
  | k::ks => let (a,b) := cl x ks; ((k:α)/10^16+2*x*a-b,a)
def poly {α : Type} [Field α] (x : α) (ks : List ℤ) : α :=
  x * (cl x ks).1 - (cl x ks).2
def hc (x : ℂ) := poly (4*x/(Real.pi:ℂ)-1) coeffs
def hr (x : ℝ) := poly (4*x/Real.pi-1) coeffs
def Kreal (h : ℝ → ℝ) (x : ℝ) := Real.log (1+x^2)/2+h (Real.arctan |x|)
def normG : ℝ := 1/Real.sqrt (2*Real.pi)
def joined (u v : ℝ) := normG*Real.exp v*Real.exp (-(Real.exp v)^2/2)*
    (Kreal hr (1-u*Real.exp v)+Kreal hr (1+u*Real.exp v))
end
end A344388.High
namespace A344388.Low
open A344388.High
noncomputable section
def realData (s q v : ℝ) := q * Real.exp v *
  Real.exp (-(Real.exp v)^2/2) * Real.exp (-(Real.exp s)^2/2) *
  (Real.exp (Real.exp (v+s)) + Real.exp (-Real.exp (v+s))) *
  (s + (Real.log (1+(Real.exp (v-s))^2)/2 + hr (Real.arctan (Real.exp (v-s)))))
end
end A344388.Low

namespace A344388.Fixed
open A344388.High A344388.Scalar
theorem clBox_sound {S:ℤ} (hS:0<S) {z:Checked} {t:ℝ} (hz:cert S z t) (ks:List ℤ):
    cert S (clBox S z ks).1 (cl t ks).1 ∧ cert S (clBox S z ks).2 (cl t ks).2:=by
  induction ks with
  | nil => exact ⟨sure_sound (by simpa [cl] using exact_encl S 0),sure_sound (by simpa [cl] using exact_encl S 0)⟩
  | cons k ks ih =>
    have h:cert S (sure (rat S k (10^16))) ((k:ℝ)/10^16):=sure_sound (by convert rat_encl S k (10^16) (by norm_num) using 2 <;> norm_num)
    have ht:cert S (sure (two S)) 2:=sure_sound (by simpa [two] using exact_encl S 2)
    exact ⟨subC_sound (addC_sound h (multC_sound hS (multC_sound hS ht hz) ih.1)) ih.2,ih.1⟩
theorem hrC_sound {S:ℤ} (hs:0<S) {z:Checked} {t:ℝ} (h:cert S z t):cert S (hrC S z) (hr t):=by
  let w:=subC (divC S (multC S (sure (exactInt S 4)) z) (sure (piB S))) (sure (one S))
  have e:cert S w (4*t/Real.pi-1):=
    subC_sound (divC_sound hs (multC_sound hs (sure_sound (by simpa using exact_encl S 4)) h)
      (sure_sound (piB_sound hs))) (sure_sound (one_enc S))
  have p:=clBox_sound hs e coeffs
  exact subC_sound (multC_sound hs e p.1) p.2
lemma absC_sound {S:ℤ} (hs:0<S) {z:Checked} {t:ℝ} (h:cert S z t):cert S (absC z) |t|:=by
  intro ck;have v:=h ck
  change encl S (absBox z.box) _
  have sp:(0:ℝ)<S:=by exact_mod_cast hs
  unfold absBox;split_ifs with hu hl
  · have u:(z.box.hi:ℝ)≤0:=by exact_mod_cast hu
    rw [abs_of_nonpos (nonpos_of_mul_nonpos_right (v.2.trans u) sp)];exact neg_encl v
  · have l:(0:ℝ)≤z.box.lo:=by exact_mod_cast hl
    rw [abs_of_nonneg (nonneg_of_mul_nonneg_right (l.trans v.1) sp)];exact v
  · constructor
    · simp;positivity
    · push_cast;rw [max_comm];rcases le_total 0 t with p|p
      · rw [abs_of_nonneg p];exact v.2.trans (le_max_left ..)
      · rw [abs_of_nonpos p,mul_neg];exact (neg_le_neg v.1).trans (le_max_right ..)
theorem lgC_sound {S:ℤ} (hs:0<S) {z:Checked} {t:ℝ} (h:cert S z t):cert S (lgC S z) (Real.log (1+t^2)/2):=by
  have p:=multC_sound hs (lnC_sound hs (addC_sound (sure_sound (one_enc S)) (multC_sound hs h h))) (sure_sound (half_enc S))
  simpa [lgC,pow_two,div_eq_mul_inv] using p
theorem kC_sound {S:ℤ} (hs:0<S) {z:Checked} {t:ℝ} (h:cert S z t):cert S (kC S z) (Kreal hr t):=
  addC_sound (lgC_sound hs h) (hrC_sound hs (atanC_sound hs (absC_sound hs h)))
#print axioms kC_sound
end A344388.Fixed
namespace A344388.Fixed
open A344388.Scalar Finset
lemma gridUnit_sound {S:ℤ} (hS:0<S) (sgn:Bool) :
    encl S (gridUnit S sgn) (Real.exp ((if sgn then -1 else 1)/128)) := by
  let c:ℤ:=if sgn then -1 else 1
  have r:=rat_encl S c 128 (by decide)
  have e:=expCore_sound hS r
  have h:|(c:ℝ)/128|=1/128:=by cases sgn <;> norm_num [c]
  have err:=Real.exp_bound (x:=(c:ℝ)/128) (by rw [h];norm_num) (n:=18) (by decide)
  rw [h] at err
  have g:|Real.exp ((c:ℝ)/128)-∑ i∈range 18, ((c:ℝ)/128)^i/(i.factorial:ℝ)| ≤ ((1:ℤ):ℝ)/((10^48:ℤ):ℝ):=
    err.trans (by norm_num [Nat.factorial])
  have q:=withError_sound hS e (d:=(10^48:ℤ)) (by norm_num) g
  cases sgn <;> simpa [c,gridUnit] using q
lemma powGrid_sound {S:ℤ} (hS:0<S) (b:Box) (x:ℝ) (hb:encl S b x) (n:ℕ):encl S (powGrid S b n) (x^n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases z:n=0
    · subst n;simp [powGrid];simpa using exact_encl S 1
    · rw [powGrid,dif_neg z]
      have u:=ih (n/2) (Nat.div_lt_self (Nat.zero_lt_of_ne_zero z) (by decide))
      have sq:=mult_encl hS u u
      split_ifs with he
      · have e:n=n/2+n/2:=by omega
        have ee:x^n = x^(n/2)*x^(n/2) := by conv_lhs=>rw [e,pow_add]
        rw [ee]
        exact sq
      · have e:n=n/2+n/2+1:=by omega
        have ee:x^n = (x^(n/2)*x^(n/2))*x := by conv_lhs=>rw [e,pow_succ,pow_add]
        rw [ee]
        exact mult_encl hS sq hb
theorem expGrid_sound {S:ℤ} (hS:0<S) (j:ℤ):encl S (expGrid S j) (Real.exp ((j:ℝ)/128)):= by
  cases j with
  | ofNat n =>
    have e:=powGrid_sound hS _ _ (gridUnit_sound hS false) n
    simp only [expGrid]
    convert e using 1
    rw [←Real.exp_nat_mul];simp;ring
  | negSucc n =>
    have e:=powGrid_sound hS _ _ (gridUnit_sound hS true) (n+1)
    simp only [expGrid]
    convert e using 1
    rw [←Real.exp_nat_mul];simp;push_cast;ring
#print axioms gridUnit_sound
#print axioms expGrid_sound
end A344388.Fixed
namespace A344388.Fixed
open A344388.High A344388.Low
noncomputable def param (j:ℤ):ℝ:=(j:ℝ)/128
lemma param_add (i j:ℤ):param (i+j)=param i+param j:=by simp [param,add_div]
lemma param_sub (i j:ℤ):param (i-j)=param i-param j:=by simp [param,sub_div]
lemma xok {S:ℤ} (hs:0<S) (j:ℤ):cert S (X S j) (Real.exp (param j)):=sure_sound (expGrid_sound hs _)
lemma eGauss_ok {S:ℤ} (hs:0<S) (a:Checked) {z:ℝ} (h:cert S a z):cert S (eGauss S a) (Real.exp (-z^2/2)) := by
  have e:=expC_sound hs (negC_sound (multC_sound hs (multC_sound hs h h) (sure_sound (half_enc S))))
  change cert S _ _
  rw [show -z^2/2 = -(z*z*(1/2)) by ring];exact e
lemma weight_ok {S:ℤ} (hs:0<S) (j:ℤ):cert S (weightC S j) (normG*Real.exp (param j)*Real.exp (-(Real.exp (param j))^2/2)):=
  multC_sound hs (multC_sound hs (sure_sound (phiB_sound hs)) (xok hs j)) (eGauss_ok hs _ (xok hs j))
end A344388.Fixed
namespace A344388.Cert
noncomputable section
end
end A344388.Cert

namespace A344388.Tabulate
end A344388.Tabulate
namespace A344388.Fixed
open A344388.Tabulate
end A344388.Fixed
namespace A344388.PackedTaylor
open A344388.Fixed

set_option maxRecDepth 10000
set_option exponentiation.threshold 2000
open A344388.High
lemma red_sound {b:Box}{x:ℝ} (h:encl Qscale b x):encl E (red b) x:=by
 let D:ℤ:=2^(1052:ℕ)
 have dp:0<D:=by decide +kernel
 have e:0<(D:ℝ):=by exact_mod_cast dp
 have low:(↑(b.lo/D):ℝ)*(D:ℝ)≤(b.lo:ℝ):=by exact_mod_cast downInt b.lo D dp
 have upp:(b.hi:ℝ)≤(up b.hi D:ℝ)*(D:ℝ):=by exact_mod_cast upInt b.hi D dp
 have qe:Qscale=E*D:=by decide +kernel
 have es:(Qscale:ℝ)=(E:ℝ)*(D:ℝ):=by exact_mod_cast qe
 constructor
 · change (↑(b.lo/D):ℝ)≤E*x
   apply (mul_le_mul_iff_left₀ e).mp
   calc _ ≤ (b.lo:ℝ) :=low
        _ ≤ Qscale*x :=h.1
        _ = ((E:ℝ)*x)*(D:ℝ):=by rw [es];ring
 · change (E:ℝ)*x≤up b.hi D
   apply (mul_le_mul_iff_left₀ e).mp
   calc _ = (Qscale:ℝ)*x:=by rw [es];ring
        _ ≤ b.hi:=h.2
        _ ≤ _:=upp
theorem Adata_real (j:ℕ) (ho:(Adata j).2.2=true):
 encl E (Adata j).1 ((((4*wInt 1264 j:ℤ):ℝ)/((128*A344388.Cert.D:ℤ):ℝ))*
  (normG*Real.exp (param (v j))*Real.exp (-(Real.exp (param (v j)))^2/2))) ∧
 encl E (Adata j).2.1 (Real.exp (param (v j-504))):=by
 constructor
 · apply red_sound
   apply (multC_sound Qscale_pos (sure_sound (rat_encl Qscale (4*wInt 1264 j) (128*A344388.Cert.D) (by decide +kernel))) (weight_ok Qscale_pos (v j))) ho
 · exact red_sound (xok Qscale_pos (v j-504) rfl)
theorem Hdata_real (i0:ℤ) (m w:ℕ) (ho:(Hdata i0 m w).2=true):
 encl E (Hdata i0 m w).1 (4+Kreal hr (Real.exp (param (v w-idx i0 (m-1))))):=by
 exact add_encl (exact_encl E 4) (red_sound (kC_sound Qscale_pos (xok Qscale_pos _) ho))
theorem Rdata_real (i:ℤ) (ho:(Rdata i).2.2.2=true):
 encl E (Rdata i).1 (Real.exp (-(Real.exp (param i))^2/2)) ∧
 encl E (Rdata i).2.1 (Kreal hr (Real.exp (param i))) ∧
 encl E (Rdata i).2.2.1 (Real.exp (param (i+504))):=by
 obtain ⟨h1,h2⟩:=Bool.and_eq_true_iff.mp ho
 exact ⟨red_sound (eGauss_ok Qscale_pos _ (xok Qscale_pos i) h1),
  red_sound (kC_sound Qscale_pos (xok Qscale_pos i) h2),red_sound (xok Qscale_pos _ rfl)⟩
#print axioms Adata_real
#print axioms Hdata_real
#print axioms Rdata_real
end A344388.PackedTaylor
namespace A344388.Kronecker
open Finset
/-- A single global digit budget gives every digit of a sparse polynomial at once. -/
theorem digits_combine {ι : Type*} (s : Finset ι) (w e : ι → ℕ) (b k:ℕ)
    (hb:1<b) (cap:∑ j∈s,w j < b):
    ((∑ j∈s,w j*b^(e j)) / b^k) % b = ∑ j∈s,if e j=k then w j else 0 := by
  let ll:=∑ j∈s,if e j<k then w j*b^(e j) else 0
  let mm:=∑ j∈s,if e j=k then w j else 0
  let hh:=∑ j∈s,if k<e j then w j*b^(e j-(k+1)) else 0
  have hp:0<b^k:=Nat.pow_pos (by omega : 0<b)
  have hm:mm<b:=lt_of_le_of_lt (Finset.sum_le_sum (fun j _=> by
    change (if e j=k then w j else 0) ≤ w j
    split <;> omega)) cap
  have hl:ll<b^k:=by
    cases k with
    | zero=>simp [ll]
    | succ k=>
      
      have h1:ll≤(∑ j∈s,w j)*b^k:=by
        dsimp [ll];rw [Finset.sum_mul];apply Finset.sum_le_sum;intro j hj
        split_ifs with h
        · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
        · omega
      exact lt_of_le_of_lt h1 (by rw [pow_succ];simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right cap (Nat.pow_pos (n:=k) (by omega : 0<b)))
  have eq:(∑ j∈s,w j*b^(e j)) = ll+(mm+b*hh)*b^k:=by
    dsimp [ll,mm,hh];rw [add_mul,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro j hj
    rcases lt_trichotomy (e j) k with h|h|h
    · simp [h,ne_of_lt h,not_lt_of_ge h.le]
    · simp [h]
    · have eq:e j = (e j-(k+1)) + k + 1:=by omega
      have hp2:b^(e j) = b^(e j-(k+1))*b^k*b:=by conv_lhs=>rw [eq,pow_succ,pow_add]
      simp [h,(ne_of_gt h),not_lt_of_ge h.le,hp2];ring
  change _ = mm
  rw [eq,Nat.add_mul_div_right _ _ hp,Nat.div_eq_of_lt hl,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hm]
#print axioms digits_combine
theorem packed_triple {α β γ : Type*} (A:Finset α) (C:Finset β) (K:Finset γ)
    (a:α→ℕ) (c:β→ℕ) (h:γ→ℕ) (ea:α→ℕ) (ec:β→ℕ) (eh:γ→ℕ) (D t:ℕ)
    (hb:1<D) (cap:(∑u∈A,a u)*(∑v∈C,c v)*(∑w∈K,h w)<D) :
    (((∑u∈A,a u*D^ea u)*(∑v∈C,c v*D^ec v)*(∑w∈K,h w*D^eh w))/D^t)%D =
    ∑u∈A,∑v∈C,∑w∈K,if ea u+ec v+eh w=t then a u*c v*h w else 0 := by
  let M:=A ×ˢ (C ×ˢ K)
  let weight:=fun p:α×β×γ=>a p.1*c p.2.1*h p.2.2
  let ee:=fun p:α×β×γ=>ea p.1+ec p.2.1+eh p.2.2
  have hc:∑p∈M,weight p<D:=by
    simpa only [M,weight,Finset.sum_product,←Finset.mul_sum,←Finset.sum_mul,mul_assoc] using cap
  have hh:=digits_combine M weight ee D t hb hc
  simp only [M,weight,ee,Finset.sum_product] at hh
  rw [←hh];congr 2
  conv_lhs =>rw [mul_assoc,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro u hu
  conv_lhs =>rw [←mul_assoc];lhs;rw [Finset.mul_sum]
  conv_lhs=>rw [Finset.sum_mul]
  apply Finset.sum_congr rfl;intro v hv
  rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro w hw;simp only [pow_add];ring
#print axioms packed_triple
end A344388.Kronecker
namespace A344388.Kronecker
open Finset
theorem convolution_rows (n m i D:ℕ) (a h:ℕ→ℕ)
    (hn:0<n) (hm:0<m) (hi:i<m) (hd:1<D)
    (cap:(∑j∈range n,a j)*(∑w∈range (n+m-1),h w)<D):
    ((∑j∈range n,a j*D^j)*(∑w∈range (n+m-1),h w*D^(n+m-2-w)) / D^(n-1+i))%D
      =∑j∈range n,a j*h (j+(m-1-i)):=by
  have c:=packed_triple (range n) (range (n+m-1)) (range 1) a h (fun _=>1)
    id (fun w=>n+m-2-w) (fun _=>0) D (n-1+i) hd (by simpa using cap)
  simp only [Finset.sum_range_one,pow_zero,mul_one,id_eq,add_zero] at c
  rw [c];apply sum_congr rfl;intro j hj
  have hj':=mem_range.mp hj
  have h0:j+(m-1-i)∈range (n+m-1):=mem_range.mpr (by omega)
  rw [sum_eq_single_of_mem (j+(m-1-i)) h0 (by
    intro w hw ne;have h1:=mem_range.mp hw
    exact if_neg (by omega))]
  exact if_pos (by omega)
#print axioms convolution_rows
end A344388.Kronecker
namespace A344388.Kronecker
open Finset
noncomputable def dot (a h:ℕ→ℕ) (n m i D:ℕ):ℕ:=
 ((∑j∈range n,a j*D^j)*(∑w∈range (n+m-1),h w*D^(n+m-2-w))/D^(n-1+i))%D
theorem signed_real_rows (n m i D:ℕ) (a h:ℕ→ℝ) (pl ph ml mh hl hh:ℕ→ℕ) (S:ℝ)
    (hn:0<n) (hm:0<m) (hi:i<m) (hd:1<D) (hs:0<S)
    (dataA:∀ j<n, (pl j:ℝ)-mh j≤S*a j ∧ S*a j≤(ph j:ℝ)-ml j)
    (dataH:∀ w<n+m-1, (hl w:ℝ)≤S*h w ∧ S*h w≤hh w)
    (cap1:(∑j∈range n,pl j)*(∑w∈range (n+m-1),hl w)<D)
    (cap2:(∑j∈range n,ph j)*(∑w∈range (n+m-1),hh w)<D)
    (cap3:(∑j∈range n,ml j)*(∑w∈range (n+m-1),hl w)<D)
    (cap4:(∑j∈range n,mh j)*(∑w∈range (n+m-1),hh w)<D):
    (dot pl hl n m i D:ℝ)-dot mh hh n m i D ≤ S^2*∑j∈range n,a j*h (j+(m-1-i)) ∧
    S^2*∑j∈range n,a j*h (j+(m-1-i)) ≤ (dot ph hh n m i D:ℝ)-dot ml hl n m i D :=by
  unfold dot
  rw [convolution_rows _ _ _ _ _ _ hn hm hi hd cap1,convolution_rows _ _ _ _ _ _ hn hm hi hd cap2,
      convolution_rows _ _ _ _ _ _ hn hm hi hd cap3,convolution_rows _ _ _ _ _ _ hn hm hi hd cap4]
  push_cast
  rw [mul_sum,←sum_sub_distrib,←sum_sub_distrib]
  constructor <;> apply sum_le_sum <;> intro j hj
  all_goals
    have jn:=mem_range.mp hj
    have hw:=dataH (j+(m-1-i)) (by omega)
    have ha:=dataA j jn
    have hp:0≤S*h (j+(m-1-i)):=le_trans (Nat.cast_nonneg _) hw.1
  · have u:=mul_le_mul_of_nonneg_right ha.1 hp
    have l:=mul_le_mul_of_nonneg_left hw.1 (Nat.cast_nonneg (pl j):0≤(pl j:ℝ))
    have v:=mul_le_mul_of_nonneg_left hw.2 (Nat.cast_nonneg (mh j):0≤(mh j:ℝ))
    nlinarith only [u,l,v]
  · have u:=mul_le_mul_of_nonneg_right ha.2 hp
    have l:=mul_le_mul_of_nonneg_left hw.1 (Nat.cast_nonneg (ml j):0≤(ml j:ℝ))
    have v:=mul_le_mul_of_nonneg_left hw.2 (Nat.cast_nonneg (ph j):0≤(ph j:ℝ))
    nlinarith only [u,l,v]
#print axioms signed_real_rows
end A344388.Kronecker
namespace A344388.PackedTaylor
open Finset A344388.Kronecker
theorem pk_list (xs:List ℕ):xs.foldr (fun x p=>x+(p <<< dg)) 0 =
   ∑j∈range xs.length,xs[j]!*(2^dg)^j:=by
  induction xs with
  | nil=>simp
  | cons x l ih=>
    rw [List.foldr_cons,List.length_cons,Finset.sum_range_succ',Nat.shiftLeft_eq,ih,Finset.sum_mul]
    simp only [List.getElem!_cons_succ,List.getElem!_cons_zero,pow_zero,mul_one,pow_succ,mul_assoc]
    omega
theorem pk_array (a:Array ℕ):pkN a=∑j∈range a.size,a[j]!*(2^dg)^j:=by
  rw [pkN,←Array.foldr_toList,pk_list,Array.length_toList]
  simp only [Array.getElem!_toList]
theorem pk_rev (h:Array ℕ):pkN h.reverse=∑w∈range h.size,h[w]!*(2^dg)^(h.size-1-w):=by
  rw [pk_array,Array.size_reverse]
  apply Finset.sum_bij' (fun j _=>h.size-1-j) (fun w _=>h.size-1-w)
  · simp only [mem_range];omega
  · simp only [mem_range];omega
  · simp only [mem_range];omega
  · simp only [mem_range];omega
  · intro j hj
    have je:=mem_range.mp hj
    have jr:j<h.reverse.size:=by simpa
    have jw:h.size-1-j<h.size:=by omega
    rw [getElem!_pos h.reverse j jr,Array.getElem_reverse,getElem!_pos h (h.size-1-j) jw,
      show h.size-1-(h.size-1-j)=j by omega]
theorem extract_dot (a h:Array ℕ) (m i:ℕ) (hh:h.size=a.size+m-1):
    getd (pkN a*pkN h.reverse) (a.size-1+i)=
      dot (fun j=>a[j]!) (fun w=>h[w]!) a.size m i (2^dg):=by
 rw [getd,Nat.shiftRight_eq_div_pow,Nat.pow_mul,pk_array,pk_rev,hh]
 unfold dot
 have eq:a.size+m-1-1=a.size+m-2:=by omega
 rw [eq]
#print axioms extract_dot
end A344388.PackedTaylor
namespace A344388.PackedTaylor
open Finset
theorem slice_digit (P start i m D:ℕ) (hi:i<m):((P/D^start)%D^m)/D^i %D = P/D^(start+i)%D:=by
 have spl:D^m=D^i*D^(m-i):=by rw [←pow_add];congr 1;omega
 have hd:D∣D^(m-i):=by
   simpa only [pow_one] using Nat.pow_dvd_pow D (show 1≤m-i by omega)
 rw [spl,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ hd,Nat.div_div_eq_div_mul,←pow_add]
theorem extract_middle (P V n m:ℕ) (k:Fin m)
   (cert:(P >>> (dg*(n-1)))% 2^(dg*m)=V):
   getd P (n-1+k.val)=getd V k.val:=by
  rw [←cert]
  simp only [getd,Nat.shiftRight_eq_div_pow,Nat.pow_mul]
  exact (slice_digit P (n-1) k.val m (2^dg) k.isLt).symm
theorem fold_bias (l:List ℕ)(y:ℕ):
  l.foldr (fun x p=>x+(p <<< dg)) y =
  l.foldr (fun x p=>x+(p <<< dg)) 0 + y*(2^dg)^l.length:=by
 induction l with
 | nil=>simp
 | cons x l ih=>rw [List.foldr_cons,List.foldr_cons,ih];simp only [Nat.shiftLeft_eq,List.length_cons,pow_succ];ring
theorem pk_append (a h:Array ℕ):
 pkN (a++h)=pkN a+(pkN h <<< (dg*a.size)) :=by
 -- parentheses are explicit in the statement below if notation changes
 rw [pkN,←Array.foldr_toList,Array.toList_append,List.foldr_append,fold_bias]
 simp only [Array.foldr_toList,Array.length_toList,pkN,Nat.shiftLeft_eq,Nat.pow_mul]
#print axioms extract_middle
#print axioms pk_append
end A344388.PackedTaylor
namespace A344388.PackedTaylor
open A344388.Fixed A344388.Kronecker Finset
lemma epos:0<E:=by decide +kernel
lemma pow_sound {b:Box}{x:ℝ}(hx:encl E b x)(n:ℕ):encl E (pw b n) (x^n):=by
 induction n with
 | zero=>simpa [pw] using exact_encl E 1
 | succ k ih=>rw [pow_succ, mul_comm]; exact mult_encl epos hx ih
lemma scale_reduce {u v:ℤ}{x:ℝ} (hl:(u:ℝ)≤(E:ℝ)^2*x) (hh:(E:ℝ)^2*x≤v):
 encl E ⟨u/E,up v E⟩ x :=by
 have e:0<(E:ℝ):=by exact_mod_cast epos
 constructor
 · change (u/E:ℤ)≤(E:ℝ)*x
   apply (mul_le_mul_iff_left₀ e).mp
   calc _ ≤ (u:ℝ) :=by exact_mod_cast downInt u E epos
        _ ≤ (E:ℝ)^2*x:=hl
        _ = _ :=by ring
 · change (E:ℝ)*x≤(up v E:ℝ)
   apply (mul_le_mul_iff_left₀ e).mp
   calc _ = (E:ℝ)^2*x :=by ring
        _ ≤ (v:ℝ):=hh
        _ ≤ _:=by exact_mod_cast upInt v E epos
noncomputable def packedZ (n m i D:ℕ)(pl ph ml mh hl hh:ℕ→ℕ):Box:=
 ⟨((dot pl hl n m i D:ℤ)-dot mh hh n m i D)/E,
   up ((dot ph hh n m i D:ℤ)-dot ml hl n m i D) E⟩
noncomputable def packedM (n:ℕ)(pl ph ml mh:ℕ→ℕ):Box:=
 ⟨(↑(∑j∈range n,pl j):ℤ)-(∑j∈range n,mh j),
 (↑(∑j∈range n,ph j):ℤ)-(∑j∈range n,ml j)⟩
theorem channel_encl (n m i D:ℕ)(hn:0<n)(hm:0<m)(hi:i<m)(hd:1<D)
   (a h:ℕ→ℝ)(pl ph ml mh hl hh:ℕ→ℕ)
   (dataA:∀ j<n, (pl j:ℝ)-mh j≤(E:ℝ)*a j ∧ (E:ℝ)*a j≤(ph j:ℝ)-ml j)
   (dataH:∀ w<n+m-1, (hl w:ℝ)≤(E:ℝ)*h w ∧ (E:ℝ)*h w≤hh w)
   (cap1:(∑j∈range n,pl j)*(∑w∈range (n+m-1),hl w)<D)
   (cap2:(∑j∈range n,ph j)*(∑w∈range (n+m-1),hh w)<D)
   (cap3:(∑j∈range n,ml j)*(∑w∈range (n+m-1),hl w)<D)
   (cap4:(∑j∈range n,mh j)*(∑w∈range (n+m-1),hh w)<D)
   (s:ℤ) (k:ℕ)(z g:Box)(zr gr:ℝ)(hz:encl E z zr)(hg:encl E g gr):
   encl E (mult E g (mult E (mult E (rat E 2 (2*k).factorial) (pw z (2*k)))
         (add (packedZ n m i D pl ph ml mh hl hh) (mult E (rat E (s-512) 128) (packedM n pl ph ml mh)))))
     (gr*((2*zr^(2*k)/(2*k).factorial)*
          ∑j∈range n,a j*(h (j+(m-1-i))+((s:ℝ)/128-4)))):=by
 have e:0<(E:ℝ):=by exact_mod_cast epos
 obtain ⟨low,high⟩:=signed_real_rows n m i D a h pl ph ml mh hl hh (E:ℝ) hn hm hi hd e dataA dataH cap1 cap2 cap3 cap4
 have eqZ:encl E (packedZ n m i D pl ph ml mh hl hh) (∑j∈range n,a j*h (j+(m-1-i))):=by
   apply scale_reduce <;> push_cast <;> assumption
 have eqM:encl E (packedM n pl ph ml mh) (∑j∈range n,a j):=by
   unfold encl packedM;push_cast;rw [mul_sum,←sum_sub_distrib,←sum_sub_distrib]
   exact ⟨sum_le_sum (fun j hj=>(dataA j (mem_range.mp hj)).1),sum_le_sum (fun j hj=>(dataA j (mem_range.mp hj)).2)⟩
 have sd:encl E (rat E (s-512) 128) ((s:ℝ)/128-4):=by
   convert rat_encl E (s-512) 128 (by decide) using 1;push_cast;ring
 have c0:encl E (rat E 2 (2*k).factorial) (2/((2*k).factorial:ℝ)):=by
   convert rat_encl E 2 (2*k).factorial (by exact_mod_cast Nat.factorial_pos (2*k)) using 1 <;> push_cast <;> rfl
 have c1:=mult_encl epos c0 (pow_sound hz (2*k))
 have result:=mult_encl epos hg (mult_encl epos c1 (add_encl eqZ (mult_encl epos sd eqM)))
 rw [show (∑j∈range n,a j*(h (j+(m-1-i))+((s:ℝ)/128-4)))=(∑j∈range n,a j*h (j+(m-1-i)))+((s:ℝ)/128-4)*(∑j∈range n,a j) by
   rw [mul_sum,←sum_add_distrib];apply sum_congr rfl;intro j hj;ring]
 convert result using 1 <;> ring
#print axioms channel_encl
end A344388.PackedTaylor
namespace A344388.PackedTaylor
open A344388.Fixed A344388.High Finset
def AA (k j:ℕ):Box:=mult E (Adata j).1 (pw (Adata j).2.1 (2*k))
def HH (w:ℕ):Box := (Hdata (-4024) 818 w).1
noncomputable def Alpha (k j:ℕ):ℝ:=
 ((((4*wInt 1264 j:ℤ):ℝ)/((128*A344388.Cert.D:ℤ):ℝ))*
 (normG*Real.exp (param (v j))*Real.exp (-(Real.exp (param (v j)))^2/2)))*
 (Real.exp (param (v j-504)))^(2*k)
noncomputable def HReal (w:ℕ):ℝ:=4+Kreal hr (Real.exp (param (v w-idx (-4024) 817)))
theorem a_endpoint (k j:ℕ) (ho:(Adata j).2.2=true):
 (((AA k j).lo.toNat:ℝ)-((-(AA k j).lo).toNat:ℝ))≤(E:ℝ)*Alpha k j ∧
 (E:ℝ)*Alpha k j ≤ ((AA k j).hi.toNat:ℝ)-((-(AA k j).hi).toNat:ℝ):=by
 let a:=AA k j
 obtain ⟨h1,h2⟩:=Adata_real j ho
 have z:encl E (AA k j) (Alpha k j):=mult_encl epos h1 (pow_sound h2 _)
 have e (x:ℤ): (x.toNat:ℝ)-((-x).toNat:ℝ)=(x:ℝ):=by exact_mod_cast Int.toNat_sub_toNat_neg x
 rw [e,e];exact z
theorem h_endpoint (w:ℕ) (ho:(Hdata (-4024) 818 w).2=true)(hl:0≤(HH w).lo):
 ((HH w).lo.toNat:ℝ) ≤ (E:ℝ)*HReal w ∧ (E:ℝ)*HReal w≤((HH w).hi.toNat:ℝ):=by
 have b:encl E (HH w) (HReal w):=Hdata_real (-4024) 818 w ho
 have hh:0≤(HH w).hi:=le_trans hl (by exact_mod_cast b.1.trans b.2)
 have p (x:ℤ)(h:0≤x):(x.toNat:ℝ)=(x:ℝ):=by exact_mod_cast Int.toNat_of_nonneg h
 rw [p _ hl,p _ hh];exact b
theorem shifted_k_index (j p:ℕ)(hp:p<818):
 v (j+(818-1-p))-idx (-4024) 817=v j-idx (-4024) p:=by
 unfold v sampleIx idx
 push_cast [Nat.cast_sub (by omega : p≤817)]
 omega
def pl (k j:ℕ):ℕ:=(AA k j).lo.toNat
def ph (k j:ℕ):ℕ:=(AA k j).hi.toNat
def ml (k j:ℕ):ℕ:=(-(AA k j).hi).toNat
def mh (k j:ℕ):ℕ:=(-(AA k j).lo).toNat
def hl (w:ℕ):ℕ:=(HH w).lo.toNat
def hh (w:ℕ):ℕ:=(HH w).hi.toNat
noncomputable def cb (k p:ℕ):Box:=
 let i:=idx (-4024) p
 let z:=(Rdata i).2.2.1;let g:=(Rdata i).1
 mult E g (mult E (mult E (rat E 2 (2*k).factorial) (pw z (2*k)))
 (add (packedZ 1293 818 p (2^dg) (pl k) (ph k) (ml k) (mh k) hl hh)
   (mult E (rat E (i-512) 128) (packedM 1293 (pl k) (ph k) (ml k) (mh k)))))
noncomputable def capOK (k:ℕ):Prop:=
 ((∑j∈range 1293,pl k j)*(∑w∈range 2110,hl w)<2^dg) ∧
 ((∑j∈range 1293,ph k j)*(∑w∈range 2110,hh w)<2^dg) ∧
 ((∑j∈range 1293,ml k j)*(∑w∈range 2110,hl w)<2^dg) ∧
 ((∑j∈range 1293,mh k j)*(∑w∈range 2110,hh w)<2^dg)
theorem actual_channel (p k:ℕ) (hp:p<818) (ca:capOK k)
 (ag:∀j<1293,(Adata j).2.2=true)
 (hg:∀w<2110,(Hdata (-4024) 818 w).2=true ∧ 0≤(HH w).lo)
 (rg:(Rdata (idx (-4024) p)).2.2.2=true):
 encl E (cb k p)
   (Real.exp (-(Real.exp (param (idx (-4024) p)))^2/2)*
    ((2*(Real.exp (param (idx (-4024) p+504)))^(2*k)/(2*k).factorial)*
     ∑j∈range 1293,Alpha k j*(param (idx (-4024) p)+Kreal hr
       (Real.exp (param (v j-idx (-4024) p)))))):=by
 obtain ⟨c1,c2,c3,c4⟩:=ca
 obtain ⟨g,_,z⟩:=Rdata_real _ rg
 have H:=channel_encl 1293 818 p (2^dg) (by decide) (by decide) hp (by decide +kernel)
     (Alpha k) HReal (pl k) (ph k) (ml k) (mh k) hl hh
     (fun j hj=>a_endpoint k j (ag j hj))
     (fun w hw=>h_endpoint w (hg w hw).1 (hg w hw).2)
     c1 c2 c3 c4 (idx (-4024) p) k _ _ _ _ z g
 have E0:(∑j∈range 1293,Alpha k j*(HReal (j+(818-1-p))+((idx (-4024) p:ℝ)/128-4)))=
    ∑j∈range 1293,Alpha k j*(param (idx (-4024) p)+Kreal hr
       (Real.exp (param (v j-idx (-4024) p)))):=by
   apply sum_congr rfl;intro j hj
   simp only [HReal,shifted_k_index j p hp,param]
   ring
 rw [E0] at H;exact H
#print axioms actual_channel
end A344388.PackedTaylor
open Finset
namespace A344388.Separable
theorem real_exp_bound {x:ℝ} {n:ℕ} (h:|x|/(n+1)≤1/2):
   |Real.exp x-∑ j∈range n,x^j/(j.factorial:ℝ)|≤|x|^n/(n.factorial:ℝ)*2:=by
  have hc:‖(x:ℂ)‖/(n.succ:ℝ)≤1/2:=by simpa only [Complex.norm_real, Real.norm_eq_abs,Nat.cast_succ] using h
  convert Complex.exp_bound' (x:=(x:ℂ)) (n:=n) hc using 1 <;> norm_cast
noncomputable def expP (n:ℕ) (x:ℝ):ℝ:=∑j∈range n,x^j/(j.factorial:ℝ)
noncomputable def sep (n:ℕ) (t r:ℝ):ℝ:=∑j∈range n, (2*t^(2*j)/(2*j).factorial)*r^(2*j)
theorem paired (n:ℕ) (t r:ℝ) : expP (2*n) (t*r)+expP (2*n) (-(t*r))=sep n t r := by
  induction n with
  | zero=>simp [expP,sep]
  | succ n ih=>
    unfold expP sep at *
    rw [show 2*(n+1)=2*n+1+1 by omega]
    rw [sum_range_succ,sum_range_succ,sum_range_succ (f:=fun j=>(-(t*r))^j/(j.factorial:ℝ)),
      sum_range_succ (f:=fun j=>(-(t*r))^j/(j.factorial:ℝ)),sum_range_succ (f:=fun j=>(2*t^(2*j)/(2*j).factorial)*r^(2*j))]
    have e:(-(t*r))^(2*n)=(t*r)^(2*n):=by rw [pow_mul,pow_mul,neg_sq]
    rw [pow_succ (-(t*r)) (2*n),pow_succ (t*r) (2*n),e,←ih,mul_pow];ring
theorem small_pair_error (t r:ℝ) (ht:|t*r|≤1/6) :
    |Real.exp (t*r)+Real.exp (-(t*r))-sep 7 t r| ≤1/10^20:=by
  have bound (x:ℝ) (hx:|x|≤1/6) : |Real.exp x-expP 14 x|≤1/(2*10^20):=by
    have h:=real_exp_bound (n:=14) (x:=x) (by push_cast;linarith)
    apply h.trans
    calc
      _ ≤ (1/6:ℝ)^14/((14:ℕ).factorial:ℝ)*2 :=by gcongr
      _ ≤ _:=by norm_num [Nat.factorial]
  have h1:=bound (t*r) ht
  have h2:=bound (-(t*r)) (by simpa only [abs_neg] using ht)
  rw [←paired]
  have e:(2*7:ℕ)=14:=rfl
  rw [e,show Real.exp (t*r)+Real.exp (-(t*r))-(expP 14 (t*r)+expP 14 (-(t*r)))=
    (Real.exp (t*r)-expP 14 (t*r))+(Real.exp (-(t*r))-expP 14 (-(t*r))) by ring]
  exact (abs_add_le ..).trans (by linarith)
theorem small_weighted_error {α:Type*} (F:Finset α) (t:ℝ) (r a:α→ℝ)
    (h:∀j∈F,|t*r j|≤1/6) :
    |(∑j∈F,a j*(Real.exp (t*r j)+Real.exp (-(t*r j))))-
     (∑k∈range 7,(2*t^(2*k)/(2*k).factorial)*(∑j∈F,a j*(r j)^(2*k)))|
        ≤(∑j∈F,|a j|)/10^20:=by
  have flat:(∑k∈range 7,(2*t^(2*k)/(2*k).factorial)*(∑j∈F,a j*(r j)^(2*k)))=
      ∑j∈F,a j*sep 7 t (r j):=by
    simp only [sep,Finset.mul_sum];rw [sum_comm]
    apply sum_congr rfl;intro j hj;apply sum_congr rfl;intro k hk;ring
  rw [flat,←sum_sub_distrib,div_eq_mul_inv,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply sum_le_sum;intro j hj;rw [←mul_sub,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [one_div] using small_pair_error t (r j) (h j hj)
theorem sample_small (i v:ℝ) (hi:i≤ -756) (hv:v≤504):
    |Real.exp ((i+504)/128)*Real.exp ((v-504)/128)|≤1/6:=by
  rw [← Real.exp_add, abs_of_pos (Real.exp_pos _)]
  have hx:(i+504)/128+(v-504)/128≤ -(63/32:ℝ):=by linarith
  apply (Real.exp_le_exp.mpr hx).trans
  rw [Real.exp_neg, one_div]
  apply inv_anti₀ (by norm_num : 0<(6:ℝ))
  have h:=Real.add_one_le_exp (63/512)
  calc
    (6:ℝ) ≤ (63/512+1:ℝ)^16 := by norm_num
    _ ≤ (Real.exp (63/512))^16 := by gcongr
    _ = Real.exp (63/32) := by rw [←Real.exp_nat_mul];norm_num
theorem shifted_exp (i v:ℝ):Real.exp ((i+504)/128)*Real.exp ((v-504)/128)
   = Real.exp ((i+v)/128):=by rw [←Real.exp_add];congr 1;ring
end A344388.Separable
namespace A344388.Separable
open Real Finset A344388.Low A344388.High
noncomputable def Wt (s v w:ℝ):ℝ:=
 w*(normG*exp v*exp (-(exp v)^2/2))*exp (-(exp s)^2/2)*(s+Kreal hr (exp (v-s)))
theorem wt_le (s v w:ℝ) (hs:-32≤s ∧ s≤0) (hv:v≤4) (hw:|w|≤1/16)
 (hb:∀ q∈Set.Icc 0 (π/2), |hr q|≤1):|Wt s v w|≤5:=by
 have e2: (2:ℝ)≤exp 2:=by linarith [Real.add_one_le_exp 2]
 have norm_pos:0≤normG:=by unfold normG;positivity
 have norm_one:normG≤1:=by
   have p:1≤sqrt (2*π):=by rw [Real.le_sqrt (by norm_num) (by positivity)];nlinarith only [Real.pi_gt_three]
   unfold normG;exact (div_le_one (by linarith)).mpr p
 have ed:0<exp v:=Real.exp_pos _
 have eG:exp v*exp (-(exp v)^2/2)≤1:=by
   rw [show -(exp v)^2/2= -((exp v)^2/2) by ring,Real.exp_neg,←div_eq_mul_inv]
   apply (div_le_one (Real.exp_pos _)).mpr
   linarith only [Real.add_one_le_exp ((exp v)^2/2),sq_nonneg (exp v-1)]
 have dens:|normG*exp v*exp (-(exp v)^2/2)|≤1:=by
   rw [abs_of_nonneg (by positivity),mul_assoc]
   calc _ ≤ 1*1:=mul_le_mul norm_one eG (by positivity) (by norm_num)
        _ = _:=by ring
 have G:|exp (-(exp s)^2/2)|≤1:=by rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff];nlinarith [sq_nonneg (exp s)]
 have y:=Real.exp_pos (v-s)
 have Kbound:|Kreal hr (exp (v-s))|≤38:=by
   have q:=hb (Real.arctan |exp (v-s)|) ⟨Real.arctan_nonneg.mpr (abs_nonneg _),(Real.arctan_lt_pi_div_two _).le⟩
   have lc:0≤log (1+exp (v-s)^2):=Real.log_nonneg (by nlinarith only [sq_nonneg (exp (v-s))])
   have le1:(1:ℝ)≤exp 72 :=by rw [Real.one_le_exp_iff];norm_num
   have le2:(exp (v-s))^2≤exp 72:=by rw [←Real.exp_nat_mul,Real.exp_le_exp];push_cast;linarith
   have hh:1+(exp (v-s))^2≤exp 74:=by
     rw [show (74:ℝ)=2+72 by norm_num,Real.exp_add]
     nlinarith only [le1,le2,mul_le_mul_of_nonneg_right e2 (Real.exp_pos 72).le]
   have ll:log (1+(exp (v-s))^2)≤74:=by rw [←Real.log_exp 74];exact Real.log_le_log (by positivity) hh
   unfold Kreal
   rw [abs_le] at q ⊢;constructor <;> linarith
 have sb:|s+Kreal hr (exp (v-s))|≤70:=(abs_add_le ..).trans (by rw [abs_of_nonpos hs.2];linarith)
 unfold Wt
 rw [abs_mul,abs_mul,abs_mul]
 calc _ ≤ (1/16:ℝ)*1*1*70 := by gcongr
      _ ≤ _:=by norm_num
theorem real_data_seven {α:Type*} (F:Finset α) (s:ℝ)(v w:α→ℝ)
 (hs:-32≤s ∧ 128*s≤ -756) (hv:∀j∈F,128*v j≤504) (hw:∀j∈F,|w j|≤1/16)
 (hb:∀ q∈Set.Icc 0 (π/2), |hr q|≤1):
 |(∑j∈F,w j*realData s normG (v j)) -
   ∑k∈range 7,(2*(exp (s+504/128))^(2*k)/(2*k).factorial)*
      ∑j∈F,Wt s (v j) (w j)*(exp (v j-504/128))^(2*k)|
       ≤ (5*F.card)/10^20:=by
 have h:=small_weighted_error F (exp (s+504/128)) (fun j=>exp (v j-504/128))
             (fun j=>Wt s (v j) (w j)) (by
                intro j hj
                convert sample_small (128*s) (128*v j) hs.2 (hv j hj) using 1 <;> congr 3 <;> ring)
 have eq:∀j∈F,w j*realData s normG (v j)=Wt s (v j) (w j)*
     (exp (exp (s+504/128)*exp (v j-504/128))+
       exp (-(exp (s+504/128)*exp (v j-504/128)))):=by
   intro j hj
   rw [←exp_add,show s+504/128+(v j-504/128)=v j+s by ring]
   simp only [realData,Wt,Kreal,abs_of_pos (exp_pos (v j-s))]
   ring
 rw [sum_congr rfl eq]
 apply h.trans
 gcongr
 calc _ ≤ ∑j∈F,(5:ℝ):=sum_le_sum (fun j hj=>wt_le s (v j) (w j) ⟨hs.1,by linarith [hs.2]⟩ (by linarith [hv j hj]) (hw j hj) hb)
      _ = _:=by simp;ring
#print axioms real_data_seven
end A344388.Separable
namespace A344388.Separable
open A344388.Tabulate A344388.Fixed A344388.Cert A344388.Low A344388.High Real
theorem mixed_sum (N W:ℕ) (ns:ℕ→ℤ) (j:ℕ):
  mixed N W ns j=∑k∈range W,if k≤j ∧ j-k<N then ns k else 0:=by
 unfold mixed
 induction W with
 | zero=>simp
 | succ W ih=>simp only[List.range_succ,List.map_append,List.sum_append,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero,Finset.sum_range_succ,ih]
theorem weights_budget (N j:ℕ):
 |(((4*wInt N j:ℤ):ℝ)/((128*D:ℤ):ℝ))|≤1/16:=by
 have e:|wInt N j| ≤ ∑k∈range 30,|nums[k]!| := by
  rw [wInt,mixed_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply sum_le_sum;intro k hk
  split <;> simp
 have u:(∑ k∈range 30,|nums[k]!|)≤2*D :=by decide +kernel
 have q:|(wInt N j:ℝ)|≤2*(D:ℝ):=by exact_mod_cast e.trans u
 have d:(0:ℝ)<D:=by exact_mod_cast (show (0:ℤ)<D by decide +kernel)
 push_cast
 rw [abs_div,abs_mul,abs_of_pos (show (0:ℝ)<4 by norm_num),abs_of_pos (by positivity : 0<128*(D:ℝ))]
 apply (div_le_iff₀ (by positivity)).mpr
 linarith
noncomputable def qW (j:ℕ):ℝ:= ((4*wInt 1264 j:ℤ):ℝ)/((128*D:ℤ):ℝ)
noncomputable def v0 (j:ℕ):ℝ:=(sampleIx j 4:ℝ)/128
theorem four_actual_uniform (i:ℤ)(hlo : -4024 ≤ i) (hhi : i ≤ -756)
 (hb:∀ q∈Set.Icc 0 (π/2), |hr q|≤1):
 |(∑j∈range 1293, qW j * realData ((i:ℝ)/128) normG (v0 j)) -
   ∑k∈range 7,(2*(exp ((i:ℝ)/128+504/128))^(2*k)/(2*k).factorial)*
      ∑j∈range 1293,Wt ((i:ℝ)/128) (v0 j) (qW j)*(exp (v0 j-504/128))^(2*k)|
       ≤ 6465/10^20:=by
 apply (real_data_seven (range 1293) ((i:ℝ)/128) v0 qW ?_ ?_ ?_ hb).trans
 · norm_num
 · constructor
   · have h:(-4024:ℝ)≤ i:=by exact_mod_cast hlo
     linarith
   · have h:(i:ℝ)≤-756:=by exact_mod_cast hhi
     linarith
 · intro j hj
   have jn:=mem_range.mp hj
   have j0:(j:ℝ)≤1292:=by exact_mod_cast (show j≤1292 by omega)
   unfold v0 sampleIx;push_cast;linarith
 · intro j _;exact weights_budget 1264 j
#print axioms four_actual_uniform
end A344388.Separable
namespace A344388.PackedTaylor
open A344388.Fixed A344388.High A344388.Low A344388.Separable Finset Real
def targetDen:ℤ:=10^17
def cut:ℤ:=500200000
noncomputable def lbda:ℝ:=5588262330844/(10^14)
noncomputable def Rsum (p:ℕ):Box:=
 let i:=idx (-4024) p
 sub (sub ⟨(∑k∈range 7,(cb k p).lo),(∑k∈range 7,(cb k p).hi)⟩ (Rdata i).2.1)
     (rat E 5588262330844 (10^14))
noncomputable def finiteGate (p:ℕ):Prop:=
 (-cut)*E ≤ (Rsum p).lo*targetDen ∧ (Rsum p).hi*targetDen≤cut*E
theorem residual818_from_integer_gate (p:ℕ) (hp:p<818) (hcv:∀k<7,capOK k)
 (ag:∀j<1293,(Adata j).2.2=true)
 (hg:∀w<2110,(Hdata (-4024) 818 w).2=true ∧ 0≤(HH w).lo)
 (rg:(Rdata (idx (-4024) p)).2.2.2=true) (gate:finiteGate p)
 (hhr:∀ x∈Set.Icc 0 (π/2),|hr x|≤1):
 |(∑j∈range 1293,qW j*realData (param (idx (-4024) p)) normG (v0 j)) -
   Kreal hr (exp (param (idx (-4024) p)))-lbda|≤50020001/(10:ℝ)^16:=by
 let i:=idx (-4024) p
 let g:=exp (-(exp (param i))^2/2)
 let z:=exp (param (i+504))
 let f:=fun k:ℕ=>g*((2*z^(2*k)/(2*k).factorial)*(∑ j∈range 1293,Alpha k j*
                     (param i+Kreal hr (exp (param (v j-i))))))
 let st:=∑k∈range 7,f k
 have ce:∀k∈range 7,encl E (cb k p) (f k):=fun k hk=>actual_channel p k hp (hcv k (mem_range.mp hk)) ag hg rg
 have se:encl E ⟨(∑k∈range 7,(cb k p).lo),(∑k∈range 7,(cb k p).hi)⟩ st:=by
   unfold encl st;push_cast;rw [mul_sum]
   exact ⟨sum_le_sum (fun k hk=>(ce k hk).1),sum_le_sum (fun k hk=>(ce k hk).2)⟩
 have lam:encl E (rat E 5588262330844 (10^14)) lbda:=by
   convert rat_encl E 5588262330844 (10^14) (by decide +kernel) using 1;norm_num [lbda]
 have ebase:= (Rdata_real i rg).2.1
 have sr:encl E (Rsum p) (st-Kreal hr (exp (param i))-lbda):=sub_encl (sub_encl se ebase) lam
 have er:|st-Kreal hr (exp (param i))-lbda|≤(500200000:ℝ)/10^17:=by
   obtain ⟨hl,hh⟩:=gate
   change (-500200000:ℤ)*E≤(Rsum p).lo*10^17 at hl
   change (Rsum p).hi*10^17≤500200000*E at hh
   have l:(-500200000:ℝ)*E≤(Rsum p).lo*10^17:=by exact_mod_cast hl
   have u:(Rsum p).hi*(10^17:ℝ)≤500200000*E:=by exact_mod_cast hh
   have e:0<(E:ℝ):=by exact_mod_cast epos
   rw [abs_le];constructor
   · apply (mul_le_mul_iff_right₀ e).mp
     have:=sr.1;linarith
   · apply (mul_le_mul_iff_right₀ e).mp
     have:=sr.2;linarith
 have hi : -4024 ≤ i ∧ i≤ -756:=by unfold i idx;omega
 have q:=four_actual_uniform i hi.1 hi.2 hhr
 have ff:(∑k∈range 7,(2*(exp ((i:ℝ)/128+504/128))^(2*k)/(2*k).factorial)*
       ∑j∈range 1293,Wt ((i:ℝ)/128) (v0 j) (qW j)*(exp (v0 j-504/128))^(2*k))=st:=by
   unfold st f
   apply sum_congr rfl;intro k hk
   have e:exp ((i:ℝ)/128 + 504/128)=z:=by unfold z param;push_cast;ring_nf
   rw [e,←mul_assoc,Finset.mul_sum,Finset.mul_sum]
   apply sum_congr rfl;intro j hj
   simp only [Wt,Alpha,v0,qW,g,param,idx,v,Int.cast_sub,Int.cast_ofNat]
   push_cast
   ring_nf
 rw [ff] at q
 change |(∑j∈range 1293,qW j*realData (param i) normG (v0 j))-Kreal hr (exp (param i))-lbda|≤_
 have ee: (∑j∈range 1293,qW j*realData (param i) normG (v0 j))-Kreal hr (exp (param i))-lbda=
    ((∑j∈range 1293,qW j*realData (param i) normG (v0 j))-st)+(st-Kreal hr (exp (param i))-lbda):=by ring
 rw [ee]
 apply (abs_add_le ..).trans
 change |(∑j∈range 1293,qW j*realData ((i:ℝ)/128) normG (v0 j))-st|+_≤_
 linarith
#print axioms residual818_from_integer_gate
end A344388.PackedTaylor
namespace A344388.Shared
theorem projected (cs:List Chan)(rs:List Row)(i:Int)(hb:batchPass cs rs i=true)(p:Nat)(hp:p<rs.length):
  let a:=out cs rs[p] (i+4*(p:Int)) p
  (-500200000:Int)*E≤a.l*10^17 ∧ a.h*10^17≤500200000*E:=by
 unfold batchPass at hb
 have e:=List.all_eq_true.mp hb p (List.mem_range.mpr hp)
 simp only [dif_pos hp,okRow,decide_eq_true_eq] at e
 exact e
#print axioms projected
end A344388.Shared
namespace A344388.Shared
open Finset A344388.PackedTaylor
lemma operational_sum (f:ℕ→I)(n:ℕ): (List.range n).foldl (fun acc k=>add acc (f k)) ⟨0,0⟩ =
 ⟨∑j∈range n,(f j).l,∑j∈range n,(f j).h⟩:=by
 induction n with
 |zero=>rfl
 |succ n ih=>rw [List.range_succ,List.foldl_append];change add _ (f n)=_;rw [ih];simp [sum_range_succ,add]
lemma toBox_sub (x y:I):toBox (sub x y)=A344388.Fixed.sub (toBox x) (toBox y):=by
 simp only [toBox,sub,A344388.Fixed.sub,A344388.Fixed.add,A344388.Fixed.neg,sub_eq_add_neg]
lemma row_semantic (cs:List Chan)(r:Row)(i:ℤ)(pp p:ℕ)
 (hh:cs.length=7)(base:toBox r.base=(Rdata (idx (-4024) p)).2.1)
 (cc:∀k, (hk:k<7)→ toBox (one cs[k] r i pp k)=cb k p):
 toBox (out cs r i pp)=Rsum p:=by
 let f:=fun k:ℕ=>if h:k<cs.length then one cs[k] r i pp k else ⟨0,0⟩
 change toBox (sub (sub ((List.range 7).foldl (fun a k=>add a (f k)) ⟨0,0⟩) r.base) _) = _
 rw [operational_sum f 7,toBox_sub,toBox_sub,base]
 unfold Rsum
 congr 2
 · apply congrArg₂ A344388.Fixed.Box.mk
   · change (∑j∈range 7,(f j).l)=(∑j∈range 7,(cb j p).lo)
     apply sum_congr rfl;intro k hk
     have H:=mem_range.mp hk
     simpa only [f,toBox,dif_pos (show k<cs.length by omega)] using congrArg A344388.Fixed.Box.lo (cc k H)
   · change (∑j∈range 7,(f j).h)=(∑j∈range 7,(cb j p).hi)
     apply sum_congr rfl;intro k hk
     have H:=mem_range.mp hk
     simpa only [f,toBox,dif_pos (show k<cs.length by omega)] using congrArg A344388.Fixed.Box.hi (cc k H)
theorem row_gate (cs:List Chan)(rs:List Row)(i:ℤ)(pp p:ℕ)(hp:pp<rs.length)
 (hb:batchPass cs rs i=true)(hc:cs.length=7)(base:toBox rs[pp].base=(Rdata (idx (-4024) p)).2.1)
 (cc:∀k,(hk:k<7)→ toBox (one cs[k] rs[pp] (i+4*(pp:ℤ)) pp k)=cb k p):
 finiteGate p:=by
 have Z:=projected cs rs i hb pp hp
 have E0:=row_semantic cs rs[pp] _ pp p hc base cc
 simpa only [finiteGate,←E0,toBox,targetDen,cut,PackedTaylor.E,Shared.E] using Z
#print axioms row_gate
end A344388.Shared
namespace A344388.Shared
open Finset A344388.PackedTaylor
lemma box_mul (a b:I):toBox (mult a b)=Fixed.mult A344388.PackedTaylor.E (toBox a) (toBox b):=rfl
lemma box_rat (a d:ℤ):toBox (rat a d)=Fixed.rat A344388.PackedTaylor.E a d:=rfl
lemma box_add (a b:I):toBox (add a b)=Fixed.add (toBox a) (toBox b):=rfl
lemma box_power (a:I)(n:ℕ):toBox (power a n)=pw (toBox a) n:=by
 induction n with
 |zero=>rfl
 |succ n ih=>simp only [power,pw,box_mul,ih]
lemma fact_nat (n:ℕ):fact n=n.factorial:=by
 induction n with
 |zero=>rfl
 |succ n ih=>simp only [fact,Nat.factorial_succ,ih]
theorem one_semantic (c:Chan)(r:Row)(p k pp:ℕ)(s:ℤ)
 (hs:s=idx (-4024) p)
 (gg:toBox r.g=(Rdata s).1)(zz:toBox r.z=(Rdata s).2.2.1)
 (mlow:c.lo=((∑j∈range 1293,pl k j:ℕ):ℤ)-(∑j∈range 1293,mh k j:ℕ))
 (mhigh:c.hi=((∑j∈range 1293,ph k j:ℕ):ℤ)-(∑j∈range 1293,ml k j:ℕ))
 (d1:dig c.pl pp=(Kronecker.dot (pl k) hl 1293 818 p (2^dg):ℤ))
 (d2:dig c.ph pp=(Kronecker.dot (ph k) hh 1293 818 p (2^dg):ℤ))
 (d3:dig c.ml pp=(Kronecker.dot (ml k) hl 1293 818 p (2^dg):ℤ))
 (d4:dig c.mh pp=(Kronecker.dot (mh k) hh 1293 818 p (2^dg):ℤ)):
 toBox (one c r s pp k)=cb k p:=by
 have z0 (a:I):toBox (add ⟨0,0⟩ a)=toBox a:=by simp [toBox,add]
 simp only [one,z0,box_mul,box_add,box_rat,box_power,fact_nat,gg,zz,d1,d2,d3,d4,mlow,mhigh,hs]
 rfl
#print axioms one_semantic
end A344388.Shared
namespace A344388.Shared
open A344388.PackedTaylor
theorem chunk_dot (a h:Array ℕ) (m p pp b:ℕ) (V U:ℕ)
 (hh:h.size=a.size+m-1) (hpp:pp<32) (he:p=32*b+pp)(hp:p<m)
 (pr:((pkN a*pkN h.reverse) >>> (dg*(a.size-1)))%2^(dg*m)=V)
 (seg:(V >>> (dg*(32*b)))%2^(dg*32)=U):
 dig U pp=(Kronecker.dot (fun j=>a[j]!) (fun w=>h[w]!) a.size m p (2^dg):ℤ):=by
 have full:=extract_middle (pkN a*pkN h.reverse) V a.size m ⟨p,hp⟩ pr
 have ee : getd V (32*b+pp)=getd U pp:=by
   rw [←seg]
   simp only [getd,Nat.shiftRight_eq_div_pow,Nat.pow_mul]
   simpa only [pow_mul] using (slice_digit V (32*b) pp 32 (2^dg) hpp).symm
 rw [←he] at ee
 rw [←extract_dot a h m p hh]
 change (getd U pp:ℤ)=(getd (pkN a*pkN h.reverse) (a.size-1+p):ℤ)
 exact_mod_cast ee.symm.trans full.symm
#print axioms chunk_dot
end A344388.Shared
namespace A344388.Shared
theorem pieces_spec {us:List Nat}{v:Nat} (h:pieces v us=true)(i:Nat)(hi:i<us.length):
 (v>>>(5376*i))%(2^5376)=us[i]:=by
 induction us generalizing v i with
 | nil=>simp at hi
 | cons u us ih=>
   simp only [pieces,Bool.and_eq_true,beq_iff_eq] at h
   cases i with
   | zero=>simpa using h.1
   | succ i=>
     have q:=ih h.2 i (by simpa using hi)
     simpa [Nat.shiftRight_add,Nat.mul_succ,Nat.add_comm] using q
#print axioms pieces_spec
end A344388.Shared
namespace A344388.PackingLeaf
open A344388.PackedTaylor Finset
theorem pack_pair (xs:List ℕ):packSum xs=(pkN xs.toArray,xs.sum):=by
 unfold pkN
 rw [←Array.foldr_toList,List.toList_toArray]
 induction xs with
 | nil=>rfl
 | cons x xs ih=>
    change (x+((packSum xs).1<<<168),x+(packSum xs).2)=_
    rw [ih];rfl
theorem pack_join (xs ys:List ℕ):pkN (xs++ys).toArray=
 pkN xs.toArray + (pkN ys.toArray <<< (dg*xs.length)):=by
 have h:(xs++ys).toArray=xs.toArray++ys.toArray:=by apply Array.toList_inj.mp;simp
 rw [h];exact pk_append xs.toArray ys.toArray
theorem stack_correct (ls:List (List ℕ))(w:ℕ)
 (width:∀j, j+1<ls.length → ((ls[j]!).length=w)):
 stack (ls.map (fun xs=> (packSum xs).1)) (dg*w)=pkN ls.flatten.toArray:=by
 induction ls with
 | nil=>rfl
 | cons x xs ih=>
   cases xs with
   | nil=>simp [stack,pack_pair]
   | cons y ys=>
     have ex:x.length=w:=width 0 (by simp)
     have hh:∀j,j+1<(y::ys).length→((y::ys)[j]!).length=w:=by
       intro j hj;simpa using width (j+1) (by simp at hj ⊢;omega)
     have htail:=ih hh
     rw [List.map_cons]
     change (packSum x).1+(stack _ _ <<< (dg*w))=_
     rw [htail,pack_pair]
     simp only [List.flatten_cons,pack_join,ex]
theorem mass_correct (ls:List (List ℕ)):
  (ls.map (fun xs=>(packSum xs).2)).sum=ls.flatten.sum:=by
 simp only [pack_pair]
 induction ls with
 | nil=>rfl
 | cons x xs ih=>simp only [List.map_cons,List.sum_cons,List.flatten_cons,List.sum_append];rw [ih]
#print axioms stack_correct
#print axioms mass_correct
end A344388.PackingLeaf
