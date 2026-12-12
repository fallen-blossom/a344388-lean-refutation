import FXFinalFine
namespace A344388.FinalFine
open A344388.FineRun Real Finset Fixed PackedTaylor Poisson High Low
variable (G:Dataset)
noncomputable def sumB (p:ℕ):Box:=
  sub ⟨∑k∈range 335,(colBox G k p).lo,∑k∈range 335,(colBox G k p).hi⟩ (sub (G.H (p+4466)) (exactInt E 4))
noncomputable def fineGate (p:ℕ):Prop:=
 (5588261829:ℤ)*E≤(sumB G p).lo*10^11 ∧ (sumB G p).hi*10^11≤(5588262833:ℤ)*E
theorem residual897_of_integers (p:ℕ)(hp:p<897)(cg:∀k<335,boundCap G k)
 (fg:fineGate G p)(hc:∀x∈Set.Icc 0 (π/2),|hr x|≤1):
 |(∑j∈range 5085,fineW j*realData (param (iFine p)) normG (fineV j))-
        Kreal hr (exp (param (iFine p)))-lbda|≤503/10^11:=by
 let s:=param (iFine p)
 let st:=∑k∈range 335,colReal k p
 have h:=fine_separated (iFine p) (by unfold iFine;omega) (by unfold iFine;omega) hc
 change |(∑j∈range 5085,fineW j*realData s normG (fineV j))-st|≤_ at h
 have ch:∀k∈range 335,encl E (colBox G k p) (colReal k p):=
   fun k hk=>col_ok G k p (mem_range.mp hk) hp (cg k (mem_range.mp hk))
 have se:encl E ⟨∑k∈range 335,(colBox G k p).lo,∑k∈range 335,(colBox G k p).hi⟩ st:=by
   unfold encl st;push_cast;rw [mul_sum]
   exact ⟨sum_le_sum (fun k hk=>(ch k hk).1),sum_le_sum (fun k hk=>(ch k hk).2)⟩
 have eqidx: vFine (p+4466)-iFine 896=iFine p:=by unfold vFine sampleIx iFine;omega
 have raw:=G.hok (p+4466) (by omega)
 unfold hreal at raw;rw [eqidx] at raw
 have tmp:=sub_encl raw (exact_encl E 4)
 have base:encl E (sub (G.H (p+4466)) (exactInt E 4)) (Kreal hr (exp s)):=by
   change encl _ _ (Kreal hr (exp (param (iFine p))))
   convert tmp using 1 <;> push_cast <;> ring
 have sr:encl E (sumB G p) (st-Kreal hr (exp s)):=sub_encl se base
 have e:0<(E:ℝ):=by exact_mod_cast epos
 have l: (5588261829:ℝ)*E≤(sumB G p).lo*10^11:=by exact_mod_cast fg.1
 have u: (sumB G p).hi*(10^11:ℝ)≤(5588262833:ℝ)*E:=by exact_mod_cast fg.2
 have ll:5588261829/(10^11:ℝ)≤st-Kreal hr (exp s):=by
   apply (mul_le_mul_iff_right₀ e).mp
   linarith [sr.1]
 have uu:st-Kreal hr (exp s)≤5588262833/(10^11:ℝ):=by
   apply (mul_le_mul_iff_right₀ e).mp
   linarith [sr.2]
 change |(∑j∈range 5085,fineW j*realData s normG (fineV j))-Kreal hr (exp s)-lbda|≤_
 rw [abs_le] at h ⊢
 unfold lbda;constructor <;> linarith [h.1,h.2]
#print axioms residual897_of_integers
end A344388.FinalFine

