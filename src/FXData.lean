import FXDecode
import FXPlace
import FXOwner
import FXHReal
import FSAll
set_option maxRecDepth 8000
namespace A344388.FineRun
open A344388.FinalFine Fixed PackedTaylor Real Poisson High
def hit (k j:ℕ):Prop:=li k≤j ∧ j≤ri k
instance (k j:ℕ):Decidable (hit k j):=inferInstanceAs (Decidable (li k≤j ∧ j≤ri k))
def pRead (c:ℕ→Column)(k j:ℕ):Box:=if hit k j then decodedP (selected (c j) k) else ⟨0,1⟩
def aRead (c:ℕ→Column)(k j:ℕ):Box:=if hit k j then decodedA (selected (c j) k) else ⟨-1,1⟩
theorem read_ok (c:ℕ→Column)(hc:∀j,j<5074→authentic j (c j))(k j:ℕ)(hk:k<335)(hj:j<5085):
 encl E (pRead c k j) (prob (exp (fineV j)) k) ∧ encl E (aRead c k j) (basisA j k):=by
 have g:gaussOK (vi j):=FineShared.passG j hj
 by_cases h:hit k j
 · have z:rpBand k<5074:=maxR k hk
   have r:j≤rpBand k:=h.2
   have u:=hc j (by omega)
   have b:=goodRange j k hk (c j) u.2 h.1 h.2
   simpa only [pRead,aRead,if_pos h] using decodeColumn j k hj hk g (c j) u.1 b.1 b.2
 · have p:=sparse_unconditional k j hk hj g
   have ho:¬(li k≤j ∧ j≤ri k):=h
   rw [spBox,if_neg ho] at p
   exact ⟨by simpa only [pRead,if_neg h,fineV,vi] using p,by simpa only [aRead,if_neg h] using outA hk hj g h⟩
theorem realClampA {b:Box}{j k:ℕ}(hj:j<5085)(h:encl E b (basisA j k)):
 encl E (SafePack.clamp (-E) E b) (basisA j k):=by
 have a:=abs_le.mp (SafePack.basisA_abs hj k)
 have s:0≤(E:ℝ):=by exact_mod_cast epos.le
 apply SafePack.clamp_sound h
 · have x:=mul_le_mul_of_nonneg_left a.1 s
   push_cast;linarith
 · simpa using mul_le_mul_of_nonneg_left a.2 s
noncomputable def exactData (c:ℕ→Column)(hc:∀j,j<5074→authentic j (c j))(h:ℕ→Box)
 (hh:∀w,w<5981→(ha w).ok=true ∧ h w=hv w)(hrB:∀a∈Set.Icc 0 (π/2),|hr a|≤1):Dataset where
 P:=pRead c
 A:=fun k j=>SafePack.clamp (-E) E (aRead c k j)
 H:=fun w=>SafePack.clamp 0 (16*E) (h w)
 pok:=fun k j hk hj=>(read_ok c hc k j hk hj).1
 aok:=fun k j hk hj=>realClampA hj (read_ok c hc k j hk hj).2
 hok:=by
   intro w hw
   have hh':=hh w hw
   have lim:=h120_encl w hw hh'.1 hrB
   rw [hh'.2]
   have idem (L U:ℤ)(d:Box):SafePack.clamp L U (clip L U d)=clip L U d:=by
     cases d with
     | mk x y=>
       unfold SafePack.clamp clip
       congr 1 <;> dsimp only <;> omega
   have eq:SafePack.clamp 0 (16*E) (hv w)=hv w:=idem ..
   rwa [eq]
 hpos:=fun w _=>(SafePack.bounds 0 (16*E) (by decide +kernel) (h w)).1
theorem exactCaps (c:ℕ→Column)(hc:∀j,j<5074→authentic j (c j))(h:ℕ→Box)
 (hh:∀w,w<5981→(ha w).ok=true ∧ h w=hv w)(hrB:∀a∈Set.Icc 0 (π/2),|hr a|≤1)(k:ℕ):
 boundCap (exactData c hc h hh hrB) k:=SafePack.nocarry (aRead c k) h
#print axioms exactCaps
end A344388.FineRun
