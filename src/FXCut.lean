import FXWhole
import FXData
set_option maxRecDepth 10000
namespace A344388.FineRun
open FinalFine Fixed PackedTaylor Poisson High Real Finset
theorem prob_out25 (k j:ℕ)(hk:k<335)(hj:j<5085)(out:¬hit k j):
 prob (exp (fineV j)) k≤1/10^25:=by
 have isl:=allSignals k hk
 change pm k (loc (vi j))≤_
 by_cases lo:j<li k
 · rcases isl.1 with z|⟨h1,h2,g,h3⟩
   · omega
   · exact left_small _ _ _ (vi_mono (by omega)) h1 h2 g h3
 · have hi:ri k<j:=by
     change ¬(li k≤j ∧ j≤ri k) at out;omega
   rcases isl.2 with z|⟨m,g,h⟩
   · omega
   · exact right_small _ _ _ (vi_mono (by omega)) m g h
theorem abs_sum_le_const (f:ℕ→ℝ)(n:ℕ)(M:ℝ)(h:∀j,j<n→|f j|≤M):
 |∑j∈range n,f j|≤n*M:=calc
 _≤∑j∈range n,|f j|:=abs_sum_le_sum_abs .. 
 _≤∑_j∈range n,M:=sum_le_sum fun j hj=>h j (mem_range.mp hj)
 _=_:=by simp
theorem col_out (k p:ℕ)(hk:k<335)(hp:p<897)(out:¬hit k (p+4096))
 (B:∀x∈Set.Icc 0 (π/2),|hr x|≤1):|colReal k p|≤2/10^17:=by
 let s:=param (iFine p)
 have hp':(p:ℝ)≤896:=by exact_mod_cast (show p≤896 by omega)
 have hp0:(0:ℝ)≤p:=by positivity
 have sr:s=(-526+(p:ℝ))/128:=by unfold s param iFine;push_cast;rfl
 have sb:|s-4|≤9:=by rw [abs_le,sr];constructor<;>linarith
 have ha (j:ℕ)(hj:j<5085):|basisA j k|≤1:=SafePack.basisA_abs hj k
 have hb (j:ℕ)(hj:j<5085):|basisH (fineV j) s|≤16:=by
   have jj:(j:ℝ)≤5084:=by exact_mod_cast (show j≤5084 by omega)
   have z:=SafePack.basisH_abs (fineV j) s (by unfold fineV param sampleIx;rw [sr];push_cast;linarith) B
   simpa only [abs_of_nonneg z.1] using z.2
 have c1:=abs_sum_le_const (fun j=>basisA j k*basisH (fineV j) s) 5085 16 (by
    intro j hj;rw [abs_mul];calc _≤1*16:=mul_le_mul (ha _ hj) (hb _ hj) (abs_nonneg _) (by norm_num)
                                _=_:=by norm_num)
 have c2:=abs_sum_le_const (fun j=>basisA j k) 5085 1 (fun j hj=>ha j hj)
 let t:=((∑j∈range 5085,basisA j k*basisH (fineV j) s)+(s-4)*(∑j∈range 5085,basisA j k))
 have tb:|t|≤127125:=calc
   _≤|∑j∈range 5085,basisA j k*basisH (fineV j) s|+|(s-4)*(∑j∈range 5085,basisA j k)|:=abs_add_le .. 
   _≤5085*16+9*(5085*1):=by rw [abs_mul];exact add_le_add (by exact_mod_cast c1) (mul_le_mul sb (by exact_mod_cast c2) (abs_nonneg _) (by norm_num))
   _=_:=by norm_num
 have pe:=prob_out25 k (p+4096) hk (by omega) out
 have ix:fineV (p+4096)=s:=congrArg param (ri_ix p)
 rw [ix] at pe
 have kw:=wt_bound k
 have kw':weight k≤669:=by have kk:(k:ℝ)≤334:=by exact_mod_cast (show k≤334 by omega)
                           linarith [kw.2]
 have bound:|basisR (iFine p) k|≤1338/10^25:=by
   change |2*weight k*prob (exp s) k|≤_
   rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) kw.1) (prob_le_one _ _).1)]
   calc 2*weight k*prob (exp s) k≤(2:ℝ)*669*(1/10^25):=by gcongr; exact (prob_le_one _ _).1
        _=_:=by norm_num
 change |basisR (iFine p) k*t|≤_
 rw [abs_mul]
 calc _≤1338/10^25*127125:=mul_le_mul bound tb (abs_nonneg _) (by norm_num)
      _≤_:=by norm_num
theorem zeroed_tail (p:ℕ)(hp:p<897)(B:∀x∈Set.Icc 0 (π/2),|hr x|≤1):
 |(∑k∈range 335,colReal k p)-(∑k∈range 335,if hit k (p+4096) then colReal k p else 0)|≤67/10^16:=by
 rw [←sum_sub_distrib]
 have e:=abs_sum_le_const (fun k=>colReal k p - (if hit k (p+4096) then colReal k p else 0)) 335 (2/10^17) (by
   intro k hk;by_cases z:hit k (p+4096)
   · simp [z];norm_num
   · simpa only [if_neg z,sub_zero] using col_out k p hk hp z B)
 exact e.trans (by norm_num)
#print axioms col_out
#print axioms zeroed_tail
end A344388.FineRun
