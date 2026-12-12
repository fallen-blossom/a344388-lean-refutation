import Analytic818
open Finset
namespace A344388.LagrangeMesh
def sideProd (x:ℝ)(r:ℕ):ℝ:=∏q∈(range 15).erase r,(x+q)*(q+1-x)
def den (r:ℕ):ℕ:=(14-r).factorial*(15+r).factorial
noncomputable def lhs (x:ℝ)(r:ℕ):ℝ:=(-1)^r*(r+1-x)*sideProd x r/den r
noncomputable def rhs (x:ℝ)(r:ℕ):ℝ:=(-1)^r*(x+r)*sideProd x r/den r
def cRat (r:ℕ):ℚ:= ((2*r+1:ℕ):ℚ)*
 (∏q∈(range 15).erase r,((q:ℚ)+1/2)^2)/den r
theorem cRatSum : (∑ r∈range 15,cRat r)=2165115508033649/1125899906842624:=by decide +kernel
lemma denpos (r:ℕ):0<den r :=Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
theorem paired_le (x:ℝ)(h0:0≤x)(h1:x≤1)(r:ℕ):
 |lhs x r|+|rhs x r|≤(cRat r:ℝ):=by
 have hpos (q:ℕ):0≤(x+q)*(q+1-x):=by
   have b:0≤(q:ℝ):=by positivity
   apply mul_nonneg <;> linarith
 have s0:0≤sideProd x r:=prod_nonneg (fun q _=>hpos q)
 have s1:sideProd x r≤∏q∈(range 15).erase r,((q:ℝ)+1/2)^2:=by
   apply prod_le_prod (fun q _=>hpos q)
   intro q _;nlinarith [sq_nonneg (x-1/2)]
 have d0:0<(den r:ℝ):=by exact_mod_cast denpos r
 have r0:0≤(r:ℝ):=by positivity
 simp only [lhs,rhs,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
   abs_of_nonneg s0,abs_of_pos d0,abs_of_nonneg (show 0≤(r:ℝ)+1-x by linarith),
   abs_of_nonneg (show 0≤x+(r:ℝ) by linarith)]
 unfold cRat
 push_cast
 rw [←add_div,←add_mul]
 apply div_le_div_of_nonneg_right _ d0.le
 convert mul_le_mul_of_nonneg_left s1 (show 0≤2*(r:ℝ)+1 by positivity) using 1 <;> ring
theorem stab (x:ℝ)(hx0:0≤x)(hx1:x≤1):
 (∑r∈range 15,(|lhs x r|+|rhs x r|))≤2165115508033649/1125899906842624:=by
 calc _≤∑r∈range 15,(cRat r:ℝ):=sum_le_sum fun _ _=>paired_le x hx0 hx1 _
      _ = _ := by
        have h:=congrArg (fun z:ℚ => (z:ℝ)) cRatSum
        push_cast at h;exact h
theorem interp_error (x b:ℝ)(hx0:0≤x)(hx1:x≤1)(hb:0≤b)(a d:ℕ→ℝ)
 (ha:∀r<15,|a r|≤b)(hd:∀r<15,|d r|≤b):
 |∑r∈range 15,(lhs x r*a r+rhs x r*d r)|≤
    (2165115508033649/1125899906842624)*b:=by
 calc _≤∑r∈range 15,|lhs x r*a r+rhs x r*d r|:=abs_sum_le_sum_abs ..
      _≤∑r∈range 15,(|lhs x r|+|rhs x r|)*b:=by
         apply sum_le_sum
         intro r hr
         apply (abs_add_le ..).trans
         rw [abs_mul,abs_mul,add_mul]
         exact add_le_add (mul_le_mul_of_nonneg_left (ha _ (mem_range.mp hr)) (abs_nonneg _))
                   (mul_le_mul_of_nonneg_left (hd _ (mem_range.mp hr)) (abs_nonneg _))
      _ = _ :=by rw [sum_mul]
      _ ≤ _ :=mul_le_mul_of_nonneg_right (stab x hx0 hx1) hb
#print axioms interp_error
end A344388.LagrangeMesh
namespace A344388.LagrangeMesh
open Finset
def rq (x:ℚ)(r:ℕ):ℚ:=∏q∈(range 15).erase r,(x+q)*(q+1-x)
def lq (x:ℚ)(r:ℕ):ℚ:=(-1)^r*(r+1-x)*rq x r/den r
def hq (x:ℚ)(r:ℕ):ℚ:=(-1)^r*(x+r)*rq x r/den r
theorem point_eval : ∀j r:Fin 15,
 lq (-(j:ℚ)) r=(if j=r then 1 else 0) ∧ hq (-(j:ℚ)) r=0 ∧
 lq ((j:ℚ)+1) r=0 ∧ hq ((j:ℚ)+1) r=(if j=r then 1 else 0) :=by
 decide +kernel
theorem castL (x:ℚ)(r:ℕ):(lq x r:ℝ)=lhs (x:ℝ) r:=by
 unfold lhs lq rq sideProd;push_cast;rfl
theorem castR (x:ℚ)(r:ℕ):(hq x r:ℝ)=rhs (x:ℝ) r:=by
 unfold rhs hq rq sideProd;push_cast;rfl
theorem basis_values (j r:Fin 15):
 lhs (-(j:ℝ)) r=(if j=r then 1 else 0) ∧ rhs (-(j:ℝ)) r=0 ∧
 lhs ((j:ℝ)+1) r=0 ∧ rhs ((j:ℝ)+1) r=(if j=r then 1 else 0) :=by
 obtain ⟨a,b,c,d⟩:=point_eval j r
 let cst:=fun (z:ℚ)=>(z:ℝ)
 have aa:=congrArg cst a
 have bb:=congrArg cst b
 have cc:=congrArg cst c
 have dd:=congrArg cst d
 dsimp [cst] at aa bb cc dd
 simp only [castL,castR,Rat.cast_neg,Rat.cast_natCast,Rat.cast_add,Rat.cast_one,Rat.cast_zero,apply_ite] at aa bb cc dd
 by_cases eq:j=r <;> simp only [eq, if_pos,if_neg,not_false_eq_true] at aa bb cc dd ⊢ <;> exact ⟨aa,bb,cc,dd⟩
#print axioms basis_values
end A344388.LagrangeMesh
