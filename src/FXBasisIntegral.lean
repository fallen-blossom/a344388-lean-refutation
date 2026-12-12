import FXInnerMoment
open Finset Polynomial
namespace A344388.InnerMoment
open A344388.Cert A344388.LagrangeMesh
noncomputable section
def ax (r:ℕ):ℝ[X]:=X+C (r:ℝ)
def bx (r:ℕ):ℝ[X]:=C ((r:ℝ)+1)-X
def body (r:ℕ):ℝ[X]:=∏q∈(range 15).erase r, ax q*bx q
def lp (r:ℕ):ℝ[X]:=C ((-1:ℝ)^r/(den r:ℝ))*(bx r*body r)
def rp (r:ℕ):ℝ[X]:=C ((-1:ℝ)^r/(den r:ℝ))*(ax r*body r)
lemma body_eval (r:ℕ)(x:ℝ):(body r).eval x=sideProd x r:=by
 simp [body,ax,bx,sideProd,Polynomial.eval_prod]
lemma lp_eval (r:ℕ)(x:ℝ):(lp r).eval x=lhs x r:=by
 simp [lp,bx,lhs,body_eval];ring
lemma rp_eval (r:ℕ)(x:ℝ):(rp r).eval x=rhs x r:=by
 simp [rp,ax,rhs,body_eval];ring
lemma da (r:ℕ):(ax r).natDegree≤1:=by
 apply (Polynomial.natDegree_add_le ..).trans; simp
lemma db (r:ℕ):(bx r).natDegree≤1:=by
 unfold bx
 apply (Polynomial.natDegree_sub_le ..).trans
 apply max_le
 · rw [Polynomial.natDegree_C];decide
 · simp
lemma body_degree (r:Fin 15):(body r.val).natDegree≤28:=by
 unfold body
 calc
  _ ≤ ∑q∈(range 15).erase r.val,(ax q*bx q).natDegree:=Polynomial.natDegree_prod_le ..
  _ ≤ ∑_q∈(range 15).erase r.val,2:= by
   apply Finset.sum_le_sum; intro q _
   exact (Polynomial.natDegree_mul_le ..).trans (Nat.add_le_add (da q) (db q))
  _ = 28:=by simp [Finset.card_erase_of_mem (Finset.mem_range.mpr r.isLt)]
lemma lpdeg (r:Fin 15):(lp r.val).natDegree<30:=by
 exact ((Polynomial.natDegree_C_mul_le ..).trans ((Polynomial.natDegree_mul_le ..).trans (Nat.add_le_add (db r) (body_degree r)))).trans_lt (by decide)
lemma rpdeg (r:Fin 15):(rp r.val).natDegree<30:=by
 exact ((Polynomial.natDegree_C_mul_le ..).trans ((Polynomial.natDegree_mul_le ..).trans (Nat.add_le_add (da r) (body_degree r)))).trans_lt (by decide)
theorem integral_lhs (r:Fin 15):
 (∫ x in (0:ℝ)..1,lhs x r.val)=(wl r:ℝ):=by
 have q:=polynomial_exact (lp r) (lpdeg r)
 simp only [quad,lp_eval] at q
 rw[q]
 have h (i:Fin 15): (wl i:ℝ)*lhs (-(i.val:ℝ)) r.val+(wr i:ℝ)*lhs ((i.val:ℝ)+1) r.val
  =if i=r then (wl i:ℝ) else 0:=by
  have hh:=basis_values i r
  rw [hh.1,hh.2.2.1];by_cases hi:i=r <;> simp [hi]
 simp only[h]
 simp
theorem integral_rhs (r:Fin 15):
 (∫ x in (0:ℝ)..1,rhs x r.val)=(wr r:ℝ):=by
 have q:=polynomial_exact (rp r) (rpdeg r)
 simp only [quad,rp_eval] at q
 rw[q]
 have h (i:Fin 15): (wl i:ℝ)*rhs (-(i.val:ℝ)) r.val+(wr i:ℝ)*rhs ((i.val:ℝ)+1) r.val
  =if i=r then (wr i:ℝ) else 0:=by
  have hh:=basis_values i r
  rw[hh.2.1,hh.2.2.2];by_cases hi:i=r <;> simp [hi]
 simp only[h]
 simp
#print axioms integral_lhs
#print axioms integral_rhs
end
end A344388.InnerMoment
