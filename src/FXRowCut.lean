import FXConv
import FXCut
set_option maxRecDepth 18000
namespace A344388.FineRun
open FinalFine Fixed PackedTaylor Poisson High Low Real Finset
def zbox:Box:=⟨0,0⟩
def addN (f:ℕ→Box):ℕ→Box
 | 0=>zbox
 | n+1=>add (addN f n) (f n)
theorem addN_eq (f:ℕ→Box)(n:ℕ):addN f n=⟨∑k∈range n,(f k).lo,∑k∈range n,(f k).hi⟩:=by
 induction n with
 | zero=>simp [addN,zbox]
 | succ n ih=>rw [addN,ih,sum_range_succ,sum_range_succ];rfl
def pick (c:ℕ→Column)(p k H0 H1:ℕ):Box:=if hit k (p+4096) then evalB c k p (assess c k H0 H1) else zbox
def acc (c:ℕ→Column)(h:ℕ→Box)(p:ℕ):Box:=
 let H0:=pkh h 0; let H1:=pkh h 1
 sub (addN (fun k=>pick c p k H0 H1) 335) (sub (hm h (p+4466)) (exactInt E 4))
def gPass (z:Box):Bool:=decide ((5588261829:ℤ)*E≤z.lo*10^11 ∧ z.hi*10^11≤5588262833*E)
theorem kernelRow (c:ℕ→Column)(hc:∀j,j<5074→authentic j (c j))(h:ℕ→Box)
 (hh:∀w,w<5981→(ha w).ok=true ∧ h w=hv w)(B:∀a∈Set.Icc 0 (π/2),|hr a|≤1)
 (p:ℕ)(hp:p<897)(gate:gPass (acc c h p)=true):
 |(∑j∈range 5085,fineW j*realData (param (iFine p)) normG (fineV j))-
        Kreal hr (exp (param (iFine p)))-lbda|≤503/10^11:=by
 let s:=param (iFine p)
 let G:=exactData c hc h hh B
 let f:=fun k=>if hit k (p+4096) then colReal k p else 0
 let Q:=fun k=>pick c p k (pkh h 0) (pkh h 1)
 have cc (k:ℕ)(hk:k<335):encl E (Q k) (f k):=by
   by_cases z:hit k (p+4096)
   · simpa only [Q,pick,z,if_true,f,evalCol c hc h hh B] using col_ok G k p hk hp (exactCaps c hc h hh B k)
   · simp only [Q,pick,z,if_false,f,zbox,encl,Int.cast_zero,mul_zero,le_refl,and_self]
 have e0:encl E (addN Q 335) (∑k∈range 335,f k):=by
   rw [addN_eq];unfold encl;push_cast;rw [mul_sum]
   exact ⟨sum_le_sum (fun k hk=>(cc k (mem_range.mp hk)).1),sum_le_sum (fun k hk=>(cc k (mem_range.mp hk)).2)⟩
 have ix:vFine (p+4466)-iFine 896=iFine p:=by unfold vFine sampleIx iFine;omega
 have hR:=G.hok (p+4466) (by omega)
 unfold hreal at hR;rw[ix] at hR
 have bR:encl E (sub (hm h (p+4466)) (exactInt E 4)) (Kreal hr (exp s)):=by
   change encl E (sub (G.H (p+4466)) (exactInt E 4)) (Kreal hr (exp s))
   convert sub_encl hR (exact_encl E 4) using 1 <;>push_cast<;>ring
 have sr:encl E (acc c h p) ((∑k∈range 335,f k)-Kreal hr (exp s)):=sub_encl e0 bR
 have fg:(5588261829:ℤ)*E≤(acc c h p).lo*10^11 ∧ (acc c h p).hi*10^11≤5588262833*E:=of_decide_eq_true gate
 have pos:(0:ℝ)<E:=by exact_mod_cast epos
 have l:(5588261829:ℝ)*E≤(acc c h p).lo*10^11:=by exact_mod_cast fg.1
 have u:(acc c h p).hi*(10^11:ℝ)≤5588262833*E:=by exact_mod_cast fg.2
 have ll:5588261829/(10^11:ℝ)≤(∑k∈range 335,f k)-Kreal hr (exp s):=by
    apply (mul_le_mul_iff_right₀ pos).mp;linarith [sr.1]
 have uu:(∑k∈range 335,f k)-Kreal hr (exp s)≤5588262833/(10^11:ℝ):=by
    apply (mul_le_mul_iff_right₀ pos).mp;linarith [sr.2]
 have h1:=fine_separated (iFine p) (by unfold iFine;omega) (by unfold iFine;omega) B
 have h2:=zeroed_tail p hp B
 change |(∑j∈range 5085,fineW j*realData s normG (fineV j))-(∑k∈range 335,colReal k p)|≤_ at h1
 change |(∑k∈range 335,colReal k p)-(∑k∈range 335,f k)|≤_ at h2
 change |(∑j∈range 5085,fineW j*realData s normG (fineV j))-Kreal hr (exp s)-lbda|≤_
 rw [abs_le] at h1 h2 ⊢
 unfold lbda
 constructor <;>linarith [h1.1,h1.2,h2.1,h2.2]
#print axioms kernelRow
end A344388.FineRun
