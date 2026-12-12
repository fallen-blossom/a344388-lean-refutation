import FXCol
import FSafe
import FXSparseNodes
namespace A344388.FineRun
open Fixed PackedTaylor SafePack Poisson Real High
theorem squeeze_encl {S:ℤ}{b:Box}{x:ℝ}(h:encl S b x):encl S (expand (squeeze b)) x:=by
 let z:=(max b.lo.natAbs b.hi.natAbs).log2-92
 have d:0<(2:ℤ)^z:=by positivity
 constructor
 · exact le_trans (by exact_mod_cast downInt b.lo _ d) h.1
 · exact h.2.trans (by exact_mod_cast upInt b.hi _ d)
theorem compactProbQ (j k:ℕ)(g:gaussOK (vi j)):
 encl Qscale (pclosed (restore (lite j)).m (restore (lite j)).g k) (prob (exp (fineV j)) k):=by
 have mc:=squeeze_encl (pointM_ok (vi j))
 have gc:=squeeze_encl (eGauss_ok Qscale_pos (X Qscale (vi j)) (xok Qscale_pos (vi j)) g)
 have mval:(restore (lite j)).m = expand (squeeze (pointMean (vi j))):=rfl
 have gval:(restore (lite j)).g = expand (squeeze (pointGauss (vi j))):=rfl
 rw [mval,gval]
 change encl Qscale (expand (squeeze (pointGauss (vi j)))) _ at gc
 have g':encl Qscale (expand (squeeze (pointGauss (vi j)))) (exp (-(loc (vi j)))):=by
   change encl Qscale _ (exp (-(exp (param (vi j)))^2/2)) at gc
   simpa only [loc,neg_div] using gc
 have h:=mult_encl Qscale_pos g' (divN_sound (powGrid_sound Qscale_pos _ _ mc k) (Nat.factorial_pos k))
 exact h
theorem compactProb {j:ℕ}(k:ℕ)(g:gaussOK (vi j)):
 encl E (red (pclosed (restore (lite j)).m (restore (lite j)).g k)) (prob (exp (fineV j)) k):=red_sound (compactProbQ _ _ g)
theorem outA {k j:ℕ}(hk:k<335)(hj:j<5085)(g:gaussOK (vi j))(o:¬(li k≤j ∧ j≤ri k)):
    encl E ⟨-1,1⟩ (basisA j k):=by
 have Hp:=sparse_unconditional k j hk hj g
 simp only [spBox,if_neg o] at Hp
 have pnon:0≤prob (exp (fineV j)) k:=(prob_le_one ..).1
 have pup:(E:ℝ)*prob (exp (fineV j)) k≤1:=by change (E:ℝ)*prob (exp (param (vi j))) k≤1; have h:= Hp.2;change _ ≤ ((1:ℤ):ℝ) at h;simpa only [Int.cast_one] using h
 have ng:|normG|≤1:=by
   have h:=A344388.Scalar.normG_rational
   change |1/Real.sqrt (2*Real.pi)|≤1
   rcases abs_le.mp h with ⟨a,b⟩;apply abs_le.mpr;constructor<;>linarith
 have fac: |fineW j*normG*exp (fineV j)|≤1:=by
   rw [abs_mul,abs_mul,abs_of_pos (exp_pos _)]
   calc _≤(1/64:ℝ)*1*55:=by gcongr <;> first | exact ng | exact fineW64 j | exact WeightedWide.wide_t (fineV_cap hj)
        _ ≤ 1:=by norm_num
 have ep:(0:ℝ)≤E:=by exact_mod_cast epos.le
 have eabs: |(E:ℝ)*basisA j k|≤1:=by
   unfold basisA
   rw [show (E:ℝ)*(fineW j*normG*exp (fineV j)*prob (exp (fineV j)) k)=
     (fineW j*normG*exp (fineV j))*((E:ℝ)*prob (exp (fineV j)) k) by ring,abs_mul,abs_of_nonneg (mul_nonneg ep pnon)]
   exact (mul_le_mul fac pup (mul_nonneg ep pnon) (by norm_num)).trans_eq (one_mul _)
 simpa [encl] using abs_le.mp eabs
#print axioms compactProb
#print axioms outA
end A344388.FineRun
namespace A344388.FineRun
open Fixed Real Poisson PackedTaylor

theorem shrink_ok {S1 S2 d:ℤ}{a:Box}{x:ℝ}(pa:encl S1 a x)(hd:0<d)(hs:S1=d*S2):encl S2 (shrink a d) x:=by
 have dr:0<(d:ℝ):=by exact_mod_cast hd
 have l: (↑(a.lo/d):ℝ)*d≤a.lo:=by exact_mod_cast downInt a.lo _ hd
 have r: (a.hi:ℝ)≤(up a.hi d:ℝ)*d:=by exact_mod_cast upInt a.hi _ hd
 have e:(S1:ℝ)=d*S2:=by exact_mod_cast hs
 have L:=pa.1;have R:=pa.2
 rw [e] at L R
 change (↑(a.lo/d):ℝ)≤(S2:ℝ)*x ∧ (S2:ℝ)*x≤(up a.hi d:ℝ)
 constructor <;> apply (mul_le_mul_iff_left₀ dr).mp <;> nlinarith [e]
theorem g176 (j k:ℕ)(g:gaussOK (vi j)):
 encl S176 (seed176 (restore (lite j)) k) (prob (exp (fineV j)) k):=
 shrink_ok (compactProbQ j k g) (by decide +kernel) (by decide +kernel)
theorem mw176 (j:ℕ):encl S176 (shrink (restore (lite j)).m (2^944)) ((exp (fineV j))^2/2):=by
 have h:=squeeze_encl (pointM_ok (vi j))
 exact shrink_ok h (by decide +kernel) (by decide +kernel)
theorem next176_ok {m p:Box}{x:ℝ}(k:ℕ)(hM:encl S176 (shrink m (2^944)) (x^2/2))(hp:encl S176 p (prob x k)):
 encl S176 (next176 m p k) (prob x (k+1)):=by
 rw [prob_succ]
 change encl S176 (divN _ (k+1)) _
 simpa only [Nat.cast_succ] using divN_sound (mult_encl (by decide +kernel:S176>0) hM hp) (Nat.succ_pos k)
theorem segment_ok (j k d:ℕ)(g:gaussOK (vi j)):
 encl S176 (segment (restore (lite j)) k d) (prob (exp (fineV j)) (k+d)):=by
 induction d with
 | zero=>exact g176 j k g
 | succ d ih=>exact next176_ok _ (mw176 j) ih
theorem narrowE_ok {b:Box}{x:ℝ}(hc:encl S176 b x)(hn:0≤x)(hu:x≤1):
 encl E (narrowE b) x:=by
 have e:0≤(E:ℝ):=by exact_mod_cast epos.le
 apply SafePack.clamp_sound (shrink_ok hc (by decide +kernel) (by decide +kernel))
 · simp;exact mul_nonneg e hn
 · simpa using mul_le_mul_of_nonneg_left hu e
#print axioms segment_ok
#print axioms narrowE_ok
end A344388.FineRun
namespace A344388.FineRun
open Fixed Poisson Real PackedTaylor
theorem runP_ok {m p:Box}{x:ℝ}(k t:ℕ)(hm:encl S176 (shrink m (2^944)) (x^2/2))
 (hp:encl S176 p (prob x k)):encl S176 (runP m k p t) (prob x (k+t)):=by
 induction t generalizing k p with
 | zero=>exact hp
 | succ t ih=>
   change encl S176 (runP m (k+1) (next176 m p k) t) _
   have z:=ih (k+1) (next176_ok k hm hp)
   simpa only [Nat.succ_eq_add_one, Nat.add_right_comm k 1, Nat.add_assoc] using z
theorem unpackColReal (j k n t:ℕ)(g:gaussOK (vi j))(ht:t<n):
 ∃p:Box, (colSeed (lite j) k n/(2^288)^t)%2^288=packStep p (restore (lite j)).w ∧
     encl E (narrowE p) (prob (exp (fineV j)) (k+t)):=by
 let m:=(restore (lite j)).m
 let p:=seed176 (restore (lite j)) k
 refine ⟨runP m k p t, cachedDigit _ _ _ _ _ _ ht,?_⟩
 have h:=runP_ok k t (mw176 j) (g176 j k g)
 exact narrowE_ok h (prob_le_one ..).1 (prob_le_one ..).2
#print axioms unpackColReal
end A344388.FineRun
