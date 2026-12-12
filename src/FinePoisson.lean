import N75Wide
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
open Real Finset
namespace A344388.Poisson
noncomputable def prob (x:ℝ)(k:ℕ):ℝ:=exp (-(x^2/2))*((x^2/2)^k/(k.factorial:ℝ))
noncomputable def weight (k:ℕ):ℝ:=(4:ℝ)^k/(2*k).choose k
theorem prob_le_one (x:ℝ)(k:ℕ): 0≤prob x k ∧ prob x k≤1:=by
 constructor
 · unfold prob; positivity
 · unfold prob
   have h:=Real.pow_div_factorial_le_exp _ (show 0≤x^2/2 by positivity) k
   calc _≤exp (-(x^2/2))*exp (x^2/2):=mul_le_mul_of_nonneg_left h (exp_pos _).le
        _=1:=by rw [←exp_add];simp
theorem wt_bound (k:ℕ):0≤weight k ∧ weight k≤2*(k:ℝ)+1:=by
 have h:0<(2*k).choose k:=Nat.choose_pos (by omega)
 constructor
 · unfold weight;positivity
 · unfold weight;apply (div_le_iff₀ (by exact_mod_cast h)).mpr
   exact_mod_cast Nat.four_pow_le_two_mul_add_one_mul_central_binom k
theorem pair_factor (T R:ℝ)(k:ℕ):
 exp (-(T^2/2))*exp (-(R^2/2))*((T*R)^(2*k)/(2*k).factorial)=
 weight k*prob T k*prob R k:=by
 have h:=Nat.add_choose_mul_factorial_mul_factorial k k
 rw [←two_mul] at h
 have h2: ((2*k).choose k:ℝ)*(k.factorial:ℝ)*(k.factorial:ℝ)=(2*k).factorial:=by exact_mod_cast h
 have p:((2*k).choose k:ℝ)≠0:=by exact_mod_cast (Nat.choose_pos (show k≤2*k by omega)).ne'
 have p2: (k.factorial:ℝ)≠0:=by positivity
 unfold weight prob
 rw [←h2,pow_mul,mul_pow,div_pow,div_pow]
 field_simp
 ring_nf
 have ee : (2:ℝ)^(k*2)=4^k :=by rw [Nat.mul_comm k,pow_mul];norm_num
 rw [ee]
theorem exp_tilt (x:ℝ)(n:ℕ):
 (3/2:ℝ)^n*|exp x-Separable.expP n x|≤exp ((3/2)*|x|):=by
 let f (t:ℝ)(i:ℕ):ℝ:=t^i/(i.factorial:ℝ)
 have hs (t:ℝ):HasSum (f t) (exp t):=by rw [Real.exp_eq_exp_ℝ];exact NormedSpace.expSeries_div_hasSum_exp t
 have tails (t:ℝ):Summable (fun i=>f t (i+n)) :=(summable_nat_add_iff n).2 (hs t).summable
 have spl (t:ℝ):Separable.expP n t+(∑'i,f t (i+n))=exp t:=
    ((hs t).summable.sum_add_tsum_nat_add n).trans (hs t).tsum_eq
 have norms (i:ℕ):‖f x (i+n)‖=f |x| (i+n):=by simp [f,Real.norm_eq_abs,abs_div,abs_pow]
 have normsum:Summable (fun i=>‖f x (i+n)‖):=by simpa only [norms] using tails |x|
 have ab:|exp x-Separable.expP n x|≤∑'i,f |x| (i+n):=by
   rw [show exp x-Separable.expP n x=(∑'i,f x (i+n)) by linarith only [spl x]]
   simpa only [Real.norm_eq_abs,norms] using norm_tsum_le_tsum_norm normsum
 let B:ℝ:=3/2
 have te : ∀ i:ℕ,B^n*f |x| (i+n)≤f (B*|x|) (i+n):=by
   intro i;unfold f
   rw [mul_pow,←mul_div_assoc]
   apply div_le_div_of_nonneg_right _ (by positivity)
   exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (show 1≤B by norm_num [B]) (by omega)) (by positivity)
 have tp:0≤Separable.expP n (B*|x|):=by
   unfold Separable.expP;apply sum_nonneg;intros;positivity
 calc B^n*|exp x-Separable.expP n x| ≤ B^n*(∑'i,f |x| (i+n)) :=by gcongr
      _=∑'i,B^n*f |x| (i+n):=(tsum_mul_left).symm
      _≤∑'i,f (B*|x|) (i+n):=Summable.tsum_le_tsum te ((tails |x|).mul_left _) (tails _)
      _≤exp (B*|x|):=by linarith only [spl (B*|x|),tp]
#print axioms pair_factor
#print axioms exp_tilt
end A344388.Poisson
namespace A344388.Poisson
open Separable
noncomputable def g (T R:ℝ):=exp (-(T^2/2))*exp (-(R^2/2))
noncomputable def terms (K:ℕ)(T R:ℝ):ℝ:=∑k∈range K,2*weight k*prob T k*prob R k
lemma weighted_sep (K:ℕ)(T R:ℝ): g T R*sep K T R=terms K T R:=by
 unfold sep terms;rw [mul_sum]
 apply sum_congr rfl;intro k hk
 calc _ =2*(g T R*((T*R)^(2*k)/(2*k).factorial)):=by rw [mul_pow];ring
      _=_:=by rw [g,pair_factor];ring
theorem tilted_pair (K:ℕ)(T R:ℝ)(hT:0≤T)(hR:0≤R):
 (3/2:ℝ)^(2*K)*|g T R*(exp (T*R)+exp (-(T*R)))-terms K T R|≤
  2*exp (5/8*R^2):=by
 let z:=T*R
 have hz:0≤z:=mul_nonneg hT hR
 have x:=exp_tilt z (2*K)
 have y:=exp_tilt (-z) (2*K)
 rw [abs_of_nonneg hz] at x
 rw [abs_neg,abs_of_nonneg hz] at y
 have u:(3/2:ℝ)^(2*K)*|(exp z-expP (2*K) z)+(exp (-z)-expP (2*K) (-z))|≤2*exp (3/2*z):=by
   calc _ ≤ (3/2:ℝ)^(2*K)*(|exp z-expP (2*K) z|+|exp (-z)-expP (2*K) (-z)|):=by gcongr;exact abs_add_le .. 
        _ ≤ _:=by rw [mul_add];linarith
 have g0:0≤g T R:=by unfold g;positivity
 have b:g T R*exp (3/2*z)≤ exp (5/8*R^2):=by
   unfold g z;rw [←exp_add,←exp_add,exp_le_exp];nlinarith only [sq_nonneg (T-3/2*R)]
 rw [←weighted_sep,←mul_sub,abs_mul,abs_of_nonneg g0,←paired]
 change (3/2:ℝ)^(2*K)*(g T R*|(exp z+exp (-z))-(expP (2*K) z+expP (2*K) (-z))|)≤_
 rw [show (exp z+exp (-z))-(expP (2*K) z+expP (2*K) (-z))=(exp z-expP (2*K) z)+(exp (-z)-expP (2*K) (-z)) by ring,mul_left_comm]
 exact (mul_le_mul_of_nonneg_left u g0).trans (by linarith only [b])
theorem tail335 (T R:ℝ)(hT:0≤T)(hR:0≤R)(hr:R^2≤328):
 |g T R*(exp (T*R)+exp (-(T*R)))-terms 335 T R|≤2/10^20:=by
 have h:=tilted_pair 335 T R hT hR
 have bu:exp (5/8*R^2)≤(3:ℝ)^205:=by
   calc _ ≤ exp (205:ℝ):=exp_le_exp.mpr (by linarith)
        _ = (exp 1)^205:=by rw [←exp_nat_mul];norm_num
        _ ≤ _:=pow_le_pow_left₀ (exp_pos _).le Real.exp_one_lt_three.le _
 apply (mul_le_mul_iff_right₀ (show 0<(3/2:ℝ)^(2*335) by positivity)).mp
 apply h.trans
 calc _ ≤ 2*(3:ℝ)^205:=by gcongr
      _ ≤ _ :=by rw [show (2:ℕ)*335=67*10 by decide,pow_mul];norm_num
#print axioms tail335
end A344388.Poisson
namespace A344388.Poisson
open A344388.High A344388.Low A344388.Separable A344388.CenterShift A344388.WeightedWide
lemma r2_cap {s:ℝ}(hs:s≤370/128):(exp s)^2≤328:=by
 have e:=real_exp_bound (n:=20) (x:=(370/128:ℝ)) (by norm_num)
 norm_num [Finset.sum_range_succ,Nat.factorial] at e
 have h:exp (370/128:ℝ)≤181/10:=by linarith [(abs_le.mp e).2]
 have rr:exp s≤181/10:=(exp_le_exp.mpr hs).trans h
 nlinarith [mul_nonneg (sub_nonneg.mpr rr) (show 0≤181/10+exp s by positivity)]
theorem fine_weight_error (s v w:ℝ)(hsl:-6≤s)(hs:s≤370/128)(hv:v≤4)(hw:|w|≤1/16)
 (hb:∀q∈Set.Icc 0 (π/2), |hr q|≤1):
 |w*realData s normG v-
   (w*normG*exp v*(s+Kreal hr (exp (v-s))))*terms 335 (exp v) (exp s)|≤
     825/8/10^20:=by
 let T:=exp v
 let R:=exp s
 let L:=w*normG*T*(s+Kreal hr (exp (v-s)))
 have ng:|normG|≤1:=by
   have a:=A344388.Scalar.normG_rational
   change |1/Real.sqrt (2*Real.pi)|≤1
   rcases abs_le.mp a with ⟨l,r⟩; apply abs_le.mpr;constructor <;> linarith
 have hl:|L|≤825/16:=by
   dsimp only [L,T];rw [abs_mul,abs_mul,abs_mul,abs_of_pos (exp_pos _)]
   have hh:=bounded_factor s v hsl (by linarith) hv hb
   calc _ ≤ (1/16:ℝ)*1*55*15:=by gcongr;exact wide_t hv
        _ = _ :=by norm_num
 have b:=tail335 T R (exp_pos _).le (exp_pos _).le (r2_cap hs)
 have eq0:w*realData s normG v = L*(g T R*(exp (T*R)+exp (-(T*R)))):=by
   dsimp [L,realData,g,T,R,Kreal];rw [abs_of_pos (exp_pos _),exp_add];ring_nf
 change |w*realData s normG v-L*terms 335 T R|≤_
 rw [eq0,←mul_sub,abs_mul]
 calc _ ≤(825/16:ℝ)*(2/10^20):=mul_le_mul hl b (abs_nonneg _) (by norm_num)
      _ =_:=by norm_num
theorem finite_rows (N:ℕ)(s:ℝ)(v w:ℕ→ℝ)(hsl:-6≤s)(hs:s≤370/128)
 (hv:∀j<N,v j≤4)(hw:∀j<N,|w j|≤1/16)
 (hb:∀q∈Set.Icc 0 (π/2), |hr q|≤1):
 |(∑j∈range N,w j*realData s normG (v j))-
   ∑j∈range N,(w j*normG*exp (v j)*(s+Kreal hr (exp (v j-s))))*
                  terms 335 (exp (v j)) (exp s)|≤N*(825/8/10^20):=by
 rw [←sum_sub_distrib]
 calc _≤∑j∈range N,|w j*realData s normG (v j)-
       (w j*normG*exp (v j)*(s+Kreal hr (exp (v j-s))))*terms 335 (exp (v j)) (exp s)|:=
        Finset.abs_sum_le_sum_abs ..
      _≤∑_∈range N,(825/8/10^20:ℝ):=by
        apply sum_le_sum;intro j hj;exact fine_weight_error s (v j) (w j) hsl hs (hv j (mem_range.mp hj)) (hw j (mem_range.mp hj)) hb
      _=_:=by simp
#print axioms finite_rows
end A344388.Poisson
