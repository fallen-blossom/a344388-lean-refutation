import FSafe
import FXSparseNodes
set_option maxRecDepth 8000
namespace A344388.FinalFine
open A344388.FineRun Real Finset Fixed PackedTaylor Kronecker Poisson High Low
def iFine (p:ℕ):ℤ:=-526+(p:ℤ)
def vFine (j:ℕ):ℤ:=sampleIx j 1
noncomputable def hreal (w:ℕ):ℝ:=4+Kreal hr (exp (param (vFine w-iFine 896)))
theorem index_link (j p:ℕ)(hp:p<897):
 hreal (j+(896-p)) = basisH (fineV j) (param (iFine p)):=by
 unfold hreal basisH fineV;rw [←param_sub]
 congr 4
 unfold vFine sampleIx iFine;push_cast [Nat.cast_sub (by omega:p≤896)];omega
structure Dataset where
 P : ℕ→ℕ→Box
 A : ℕ→ℕ→Box
 H : ℕ→Box
 pok : ∀k j,k<335→j<5085→encl E (P k j) (prob (exp (fineV j)) k)
 aok : ∀k j,k<335→j<5085→encl E (A k j) (basisA j k)
 hok : ∀w,w<5981→encl E (H w) (hreal w)
 hpos : ∀w,w<5981→0≤(H w).lo
variable (G:Dataset)
def cbox (p k:ℕ):Box:=mult E (mult E (exactInt E 2) (weightB k)) (G.P k (p+4096))
lemma c_encl (p k:ℕ)(hp:p<897)(hk:k<335):encl E (cbox G p k) (basisR (iFine p) k):=by
 have e:fineV (p+4096)=param (iFine p):=by exact congrArg param (ri_ix p)
 have h:=G.pok k (p+4096) hk (by omega);rw [e] at h
 exact mult_encl epos (mult_encl epos (exact_encl E 2) (weightB_sound k)) h
def D :ℕ:=2^200
def al (k j:ℕ):ℕ:=(G.A k j).lo.toNat
def au (k j:ℕ):ℕ:=(G.A k j).hi.toNat
def bl (k j:ℕ):ℕ:=(-(G.A k j).hi).toNat
def bu (k j:ℕ):ℕ:=(-(G.A k j).lo).toNat
def mlH (w:ℕ):ℕ:=(G.H w).lo.toNat
def muH (w:ℕ):ℕ:=(G.H w).hi.toNat
def boundCap (k:ℕ):Prop :=
  (∑j∈range 5085,au G k j)*(∑w∈range 5981,muH G w)<D ∧
  (∑j∈range 5085,bu G k j)*(∑w∈range 5981,muH G w)<D
noncomputable def colBox (k p:ℕ):Box:=
 mult E (cbox G p k) (add (packedZ 5085 897 p D (al G k) (au G k) (bl G k) (bu G k) (mlH G) (muH G))
 (mult E (rat E (iFine p-512) 128) (packedM 5085 (al G k) (au G k) (bl G k) (bu G k))))
noncomputable def colReal (k p:ℕ):ℝ:=
 basisR (iFine p) k*((∑j∈range 5085,basisA j k*basisH (fineV j) (param (iFine p)))+
              (param (iFine p)-4)*(∑j∈range 5085,basisA j k))
theorem col_ok (k p:ℕ)(hk:k<335)(hp:p<897)(cap:boundCap G k):
 encl E (colBox G k p) (colReal k p):=by
 have am j (hj:j<5085): (al G k j:ℝ)-bu G k j≤(E:ℝ)*basisA j k ∧ (E:ℝ)*basisA j k≤(au G k j:ℝ)-bl G k j:=by
   have nh (a:ℤ):(a.toNat:ℝ)-((-a).toNat:ℝ)=a:=by exact_mod_cast Int.toNat_sub_toNat_neg a
   unfold al au bl bu
   rw [nh,nh];exact G.aok k j hk hj
 have hm w (hw:w<5981):(mlH G w:ℝ)≤(E:ℝ)*hreal w ∧ (E:ℝ)*hreal w≤(muH G w:ℝ):=by
   have h:=G.hok w hw
   have e:(G.H w).lo≤(G.H w).hi:=by exact_mod_cast h.1.trans h.2
   have l:(mlH G w:ℝ)=(G.H w).lo:=by exact_mod_cast Int.toNat_of_nonneg (G.hpos w hw)
   have u:(muH G w:ℝ)=(G.H w).hi:=by exact_mod_cast Int.toNat_of_nonneg ((G.hpos w hw).trans e)
   rw [l,u];exact h
 have alc:(∑j∈range 5085,al G k j) ≤∑j∈range 5085,au G k j:=by
   apply sum_le_sum;intro j hj;apply Int.toNat_le_toNat;have h:=G.aok k j hk (mem_range.mp hj);exact_mod_cast h.1.trans h.2
 have blc:(∑j∈range 5085,bl G k j) ≤∑j∈range 5085,bu G k j:=by
   apply sum_le_sum;intro j hj;apply Int.toNat_le_toNat;apply neg_le_neg;have h:=G.aok k j hk (mem_range.mp hj);exact_mod_cast h.1.trans h.2
 have hc:(∑w∈range 5981,mlH G w)≤∑w∈range 5981,muH G w:=by
   apply sum_le_sum;intro w hw;apply Int.toNat_le_toNat;have h:=G.hok w (mem_range.mp hw);exact_mod_cast h.1.trans h.2
 have e:0<(E:ℝ):=by exact_mod_cast epos
 have h:=signed_real_rows 5085 897 p D (basisA · k) hreal (al G k) (au G k) (bl G k) (bu G k) (mlH G) (muH G) E
   (by decide) (by decide) hp (by decide +kernel) e am hm ((Nat.mul_le_mul alc hc).trans_lt cap.1) cap.1
   ((Nat.mul_le_mul blc hc).trans_lt cap.2) cap.2
 have z:encl E (packedZ 5085 897 p D (al G k) (au G k) (bl G k) (bu G k) (mlH G) (muH G))
       (∑j∈range 5085,basisA j k*basisH (fineV j) (param (iFine p))):=by
   simp only [show 897-1=896 by decide,index_link _ _ hp] at h
   apply scale_reduce
   · push_cast; exact h.1
   · push_cast; exact h.2
 have m:encl E (packedM 5085 (al G k) (au G k) (bl G k) (bu G k)) (∑j∈range 5085,basisA j k):=by
   unfold encl packedM;push_cast;rw [mul_sum,←sum_sub_distrib,←sum_sub_distrib]
   exact ⟨sum_le_sum (fun j hj=>(am j (mem_range.mp hj)).1),sum_le_sum (fun j hj=>(am j (mem_range.mp hj)).2)⟩
 have sd:encl E (rat E (iFine p-512) 128) (param (iFine p)-4):=by
   convert rat_encl E (iFine p-512) 128 (by decide) using 1;unfold param;push_cast;ring
 exact mult_encl epos (c_encl G p k hp hk) (add_encl z (mult_encl epos sd m))

#print axioms col_ok
end A344388.FinalFine

