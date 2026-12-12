import FXSparseConstants
import FineSparseMath
namespace A344388.FineRun
open Fixed PackedTaylor Real Poisson
def pointMean (i:ℤ):Box:= meanB (X Qscale i).box
def pointGauss (i:ℤ):Box:=(eGauss Qscale (X Qscale i)).box
def nodeP (i:ℤ)(k:ℕ):Box:=pclosed (pointMean i) (pointGauss i) k
def gaussOK (i:ℤ):Prop:= (eGauss Qscale (X Qscale i)).ok=true
noncomputable def loc (i:ℤ):ℝ:=exp (param i)^2/2
theorem loc_mono:Monotone loc:=by
 intro i j hij
 have ii:(i:ℝ)≤j:=by exact_mod_cast hij
 unfold loc param
 gcongr
theorem loc_nonneg (i:ℤ):0≤loc i:=by unfold loc;positivity
theorem pointM_ok (i:ℤ):encl Qscale (pointMean i) (loc i):=
 mean_sound _ _ (xok Qscale_pos i rfl)
theorem nodeP_ok (i k)(g:gaussOK i):encl Qscale (nodeP i k) (pm k (loc i)):=by
 have gg:=eGauss_ok Qscale_pos _ (xok Qscale_pos i) g
 rw [show -(exp (param i))^2/2= -(loc i) by unfold loc;ring] at gg
 exact mult_encl Qscale_pos gg (divN_sound
      (powGrid_sound Qscale_pos _ _ (pointM_ok i) k) (Nat.factorial_pos k))
def small (i:ℤ)(k:ℕ):Prop := (nodeP i k).hi*10^25≤Qscale
theorem smallP (i:ℤ)(k:ℕ)(g:gaussOK i)(h:small i k):pm k (loc i)≤1/10^25:=by
 have a: (nodeP i k).hi*(10^25:ℝ)≤(Qscale:ℝ):=by exact_mod_cast h
 have u:=(nodeP_ok i k g).2
 have pos:(0:ℝ)<Qscale:=by exact_mod_cast Qscale_pos
 apply (mul_le_mul_iff_right₀ pos).mp
 linarith
def ltMode (i:ℤ)(k:ℕ):Prop:=(pointMean i).hi≤Qscale*k
def gtMode (i:ℤ)(k:ℕ):Prop:=Qscale*k≤(pointMean i).lo
lemma leMode (i:ℤ)(k:ℕ)(h:ltMode i k):loc i≤k:=by
 have he:((pointMean i).hi:ℝ)≤(Qscale:ℝ)*k:=by exact_mod_cast h
 exact (mul_le_mul_iff_right₀ (show (0:ℝ)<Qscale by exact_mod_cast Qscale_pos)).mp ((pointM_ok i).2.trans he)
lemma geMode (i:ℤ)(k:ℕ)(h:gtMode i k): (k:ℝ)≤loc i:=by
 have he:(Qscale:ℝ)*k≤(pointMean i).lo:=by exact_mod_cast h
 exact (mul_le_mul_iff_right₀ (show (0:ℝ)<Qscale by exact_mod_cast Qscale_pos)).mp (he.trans (pointM_ok i).1)
theorem left_small (i l:ℤ)(k:ℕ)(hil:i≤l)(hk:0<k)(hmode:ltMode l k)(g:gaussOK l)(h:small l k):
 pm k (loc i)≤1/10^25:=by
 obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hk.ne'
 have lim:loc l≤(j:ℝ)+1:=by exact_mod_cast leMode l _ hmode
 exact ((pm_up j) ⟨loc_nonneg _,(loc_mono hil).trans lim⟩ ⟨loc_nonneg _,lim⟩ (loc_mono hil)).trans (smallP _ _ g h)
theorem right_small (i r:ℤ)(k:ℕ)(hri:r≤ i)(hmode:gtMode r k)(g:gaussOK r)(h:small r k):
 pm k (loc i)≤1/10^25:=by
 rcases k with _ | j
 · exact (pm_zero_down (loc_mono hri)).trans (smallP _ _ g h)
 · have lim:(j:ℝ)+1≤loc r:=by exact_mod_cast geMode r _ hmode
   exact ((pm_down j) lim (lim.trans (loc_mono hri)) (loc_mono hri)).trans (smallP _ _ g h)
theorem outBox (i:ℤ)(k:ℕ)(h:pm k (loc i)≤1/10^25):
  encl E ⟨0,1⟩ (prob (exp (param i)) k):=by
 have hh:prob (exp (param i)) k≤1/10^25:=h
 have pos:(0:ℝ)<E:=by exact_mod_cast epos
 have cw:(E:ℝ)*(1/10^25)≤1:=by norm_num [E]
 simp only [encl,Int.cast_zero,Int.cast_one]
 exact ⟨mul_nonneg pos.le (prob_le_one _ _).1,(mul_le_mul_of_nonneg_left hh pos.le).trans cw⟩
#print axioms outBox
#print axioms left_small
#print axioms right_small
end A344388.FineRun
namespace A344388.FineRun
open Real Fixed PackedTaylor Poisson

def vi (j:ℕ):ℤ:=sampleIx j 1
def li (k:ℕ):ℕ:=(bands[k]!).1
def ri (k:ℕ):ℕ:=(bands[k]!).2
def spBox (k j:ℕ):Box:=if li k≤j ∧ j≤ri k then red (nodeP (vi j) k) else ⟨0,1⟩
def lSignal (k:ℕ):Prop:=li k=0 ∨
 (0<k ∧ ltMode (vi (li k-1)) k ∧ gaussOK (vi (li k-1)) ∧ small (vi (li k-1)) k)
def rSignal (k:ℕ):Prop:=ri k=5084 ∨
 (gtMode (vi (ri k+1)) k ∧ gaussOK (vi (ri k+1)) ∧ small (vi (ri k+1)) k)
theorem vi_mono :Monotone vi:=by intro i j h; unfold vi sampleIx;omega
theorem sp_sound (k j:ℕ)(hj:j<5085)(g:gaussOK (vi j))(ls:lSignal k)(rs:rSignal k):
 encl E (spBox k j) (prob (exp (param (vi j))) k):=by
 unfold spBox;split
 · exact red_sound (nodeP_ok _ _ g)
 · rename_i no;apply outBox
   by_cases lo:j<li k
   · rcases ls with z|⟨hp,hh,gg,ss⟩
     · omega
     · exact left_small _ _ _ (vi_mono (by omega)) hp hh gg ss
   · have hi:ri k<j:=by omega
     rcases rs with z|⟨hh,gg,ss⟩
     · omega
     · exact right_small _ _ _ (vi_mono (by omega)) hh gg ss
theorem ri_ix (p:ℕ):vi (p+4096)= -526+(p:ℤ):=by unfold vi sampleIx;omega
#print axioms sp_sound
end A344388.FineRun
namespace A344388.FineRun
open Fixed
theorem allSignals (k:ℕ)(hk:k<335):lSignal k ∧ rSignal k:=by
  have h:=allflags k hk
  cases e:bands[k]! with
  | mk l r =>
    simp only [flag,e, Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,ite_true,Bool.false_eq_true,if_false] at h
    simp only [lSignal,rSignal,li,ri,e,ltMode,gtMode,gaussOK,small,nodeP,pointGauss,pointMean,vi]
    constructor
    · rcases h.1 with z|⟨⟨gg,kk,mm⟩,hh⟩
      · exact Or.inl z
      · exact Or.inr ⟨kk,mm,gg,hh⟩
    · rcases h.2 with z|⟨⟨gg,mm⟩,hh⟩
      · exact Or.inl z
      · exact Or.inr ⟨mm,gg,hh⟩
theorem sparse_unconditional (k j:ℕ)(hk:k<335)(hj:j<5085)(g:gaussOK (vi j)):
 encl PackedTaylor.E (spBox k j) (Poisson.prob (Real.exp (param (vi j))) k):=
 sp_sound k j hj g (allSignals k hk).1 (allSignals k hk).2
#print axioms sparse_unconditional
end A344388.FineRun
