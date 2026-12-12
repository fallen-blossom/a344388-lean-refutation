import FineGrid
namespace A344388.SafePack
open Finset Fixed PackedTaylor
def clamp (L U:ℤ)(b:Box):Box:=⟨max L (min U b.lo),max L (min U b.hi)⟩
theorem clamp_sound {S L U:ℤ}{b:Box}{x:ℝ}(h:encl S b x)
 (lo:(L:ℝ)≤S*x)(hi:(S:ℝ)*x≤U):encl S (clamp L U b) x:=by
 unfold encl clamp;push_cast
 constructor
 · exact max_le lo (min_le_of_right_le h.1)
 · exact le_max_of_le_right (le_min hi h.2)
theorem bounds (L U:ℤ)(h:L≤U)(b:Box):
 L≤(clamp L U b).lo ∧ (clamp L U b).lo≤U ∧ L≤(clamp L U b).hi ∧ (clamp L U b).hi≤U:=
 ⟨le_max_left ..,max_le h (min_le_left ..),le_max_left ..,max_le h (min_le_left ..)⟩
theorem nocarry (a h:ℕ→Box):
 let a':=fun j=>clamp (-E) E (a j)
 let h':=fun w=>clamp 0 (16*E) (h w)
 ((∑j∈range 5085,(a' j).hi.toNat)*(∑w∈range 5981,(h' w).hi.toNat)<2^200) ∧
 ((∑j∈range 5085,(-(a' j).lo).toNat)*(∑w∈range 5981,(h' w).hi.toNat)<2^200):=by
 dsimp only
 have even:0≤E:=epos.le
 have ae: ∑j∈range 5085,(clamp (-E) E (a j)).hi.toNat≤5085*E.toNat:=by
   calc _ ≤ ∑_∈range 5085,E.toNat:=sum_le_sum fun j _=>Int.toNat_le_toNat (bounds (-E) E (by omega) _).2.2.2
        _ =_:=by simp
 have be:∑j∈range 5085,(-(clamp (-E) E (a j)).lo).toNat≤5085*E.toNat:=by
   calc _ ≤ ∑_∈range 5085,E.toNat:=sum_le_sum fun j _=>Int.toNat_le_toNat (by have l: -E≤(clamp (-E) E (a j)).lo:=(bounds (-E) E (by omega) _).1;omega)
        _ =_:=by simp
 have hh:∑w∈range 5981,(clamp 0 (16*E) (h w)).hi.toNat ≤5981*(16*E).toNat:=by
   calc _ ≤ ∑_∈range 5981,(16*E).toNat:=sum_le_sum fun w _=>Int.toNat_le_toNat (bounds 0 (16*E) (by omega) _).2.2.2
        _ =_:=by simp
 have endB:5085*E.toNat*(5981*(16*E).toNat)<2^200:=by decide +kernel
 exact ⟨(Nat.mul_le_mul ae hh).trans_lt endB,(Nat.mul_le_mul be hh).trans_lt endB⟩
#print axioms nocarry
end A344388.SafePack
namespace A344388.SafePack
open Fixed PackedTaylor FineRun Real High Poisson
theorem fineW64 (j:ℕ):|fineW j|≤1/64:=by
 have h:=Separable.weights_budget 5056 j
 change |(wInt 5056 j:ℝ)/(128*A344388.Cert.D)|≤_
 push_cast at h
 rw [show (4:ℝ)*(wInt 5056 j)/(128*A344388.Cert.D)=4*((wInt 5056 j)/(128*(A344388.Cert.D:ℝ))) by ring,abs_mul,abs_of_pos (by norm_num:0<(4:ℝ))] at h
 linarith
theorem basisA_abs {j:ℕ}(hj:j<5085)(k:ℕ):|basisA j k|≤1:=by
 have pp:=prob_le_one (exp (fineV j)) k
 have ng:|normG|≤1:=by
   have a:=A344388.Scalar.normG_rational
   change |1/Real.sqrt (2*Real.pi)|≤1
   rcases abs_le.mp a with ⟨l,r⟩; apply abs_le.mpr;constructor <;> linarith
 rw [basisA,abs_mul,abs_mul,abs_mul,abs_of_pos (exp_pos _),abs_of_nonneg pp.1]
 calc _ ≤ (1/64:ℝ)*1*55*1:=by gcongr <;> first | exact pp.1 | exact pp.2 | exact fineW64 j | exact WeightedWide.wide_t (fineV_cap hj) | exact ng
      _ ≤ _:=by norm_num
theorem basisH_abs (v s:ℝ)(hx:v-s≤8)(hc:∀z∈Set.Icc 0 (π/2),|hr z|≤1):0≤basisH v s ∧ basisH v s≤16:=by
 let u:=exp (v-s)
 have pos:0<u:=exp_pos _
 have hh:=hc (arctan |u|) ⟨arctan_nonneg.mpr (abs_nonneg _),(arctan_lt_pi_div_two _).le⟩
 have hL:0≤log (1+u^2):=log_nonneg (by nlinarith [sq_nonneg u])
 have hS:u^2≤exp (16:ℝ):=by
   dsimp [u];rw [pow_two,←exp_add,exp_le_exp];linarith
 have hi:1+u^2≤exp (18:ℝ):=by
   have em:(1:ℝ)≤exp 16:=one_le_exp_iff.mpr (by norm_num)
   have ew:(2:ℝ)≤exp 2:=by linarith [Real.add_one_le_exp (2:ℝ)]
   calc _ ≤ 2*exp (16:ℝ):=by linarith
        _ ≤exp (2:ℝ)*exp 16:=mul_le_mul_of_nonneg_right ew (exp_pos _).le
        _ = _:=by rw [←exp_add];norm_num
 have hiL:log (1+u^2)≤18:=by rw [Real.log_le_iff_le_exp (by positivity)];exact hi
 change 0≤4+(log (1+u^2)/2+hr (arctan |u|)) ∧ 4+(log (1+u^2)/2+hr (arctan |u|))≤16
 rw [abs_le] at hh;constructor <;>linarith
#print axioms basisH_abs
end A344388.SafePack
