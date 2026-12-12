import FXComplexRule
import Mathlib.LinearAlgebra.Lagrange
open Finset Polynomial
set_option maxHeartbeats 130000
set_option diagnostics true
noncomputable section
namespace A344388.InnerMoment
open A344388.Cert
def cardBasis (S:Finset ℂ)(x a:ℂ):ℂ:=∏b∈S.erase a,(x-b)/(a-b)
lemma card_basis (S:Finset ℂ)(x a:ℂ):(Lagrange.basis S id a).eval x=cardBasis S x a:=by
 rw[Lagrange.basis,eval_prod,cardBasis]
 apply prod_congr rfl;intro b hb;simp [Lagrange.basisDivisor,div_eq_mul_inv,mul_comm]
lemma card_poly (S:Finset ℂ)(F:ℂ→ℂ)(x:ℂ):
 (Lagrange.interpolate S id F).eval x=∑a∈S,cardBasis S x a*F a:=by
 classical
 rw[Lagrange.interpolate_apply,eval_finsetSum]
 apply sum_congr rfl;intro i _;simp only[eval_mul,eval_C,card_basis];ring

lemma card_integral_poly (S:Finset ℂ)(F:ℂ→ℂ)(c h:ℂ):
 (∫ x in (0:ℝ)..1,∑a∈S,cardBasis S (c+h*(x:ℂ)) a*F a)=
 (∫ x in (0:ℝ)..1,(Lagrange.interpolate S id F).eval (c+h*(x:ℂ))) :=by
 apply intervalIntegral.integral_congr; intro x _;exact (card_poly S F _).symm

lemma card_poly_degree (S:Finset ℂ)(F:ℂ→ℂ)(hc:S.card=30):
 (Lagrange.interpolate S id F).natDegree<30:=by
 have h:=Polynomial.natDegree_le_of_degree_le
  (Lagrange.degree_interpolate_le F (Function.injective_id.injOn : Set.InjOn id (S:Set ℂ)))
 rw [hc] at h
 exact h.trans_lt (by decide)

lemma card_sample_eq (S:Finset ℂ)(F:ℂ→ℂ)(a:ℂ)(ha:a∈S):
 (Lagrange.interpolate S id F).eval a = F a :=
 Lagrange.eval_interpolate_at_node F Function.injective_id.injOn ha

lemma sampling_congr (f g:ℝ→ℂ)
 (hL:∀j:Fin 15,f (-(j.val:ℝ))=g (-(j.val:ℝ)))
 (hR:∀j:Fin 15,f ((j.val:ℝ)+1)=g ((j.val:ℝ)+1)):qC f=qC g:=by
 unfold qC
 apply Finset.sum_congr rfl;intro j _
 rw[hL j,hR j]

theorem actual_card_quad (S:Finset ℂ)(F:ℂ→ℂ)(c h:ℂ)(hc:S.card=30)
 (hL:∀r:Fin 15,c+h*((-(r.val:ℝ):ℝ):ℂ)∈S)
 (hR:∀r:Fin 15,c+h*(((r.val:ℝ)+1:ℝ):ℂ)∈S):
 (∫ x in (0:ℝ)..1,∑a∈S,cardBasis S (c+h*(x:ℂ)) a*F a)
 =qC (fun x=>F (c+h*(x:ℂ))) :=
 (card_integral_poly S F c h).trans ((affine_complex_exact _ (card_poly_degree S F hc) c h).trans
   (sampling_congr _ _ (fun j=>card_sample_eq S F _ (hL j)) (fun j=>card_sample_eq S F _ (hR j))))
#print axioms actual_card_quad
end A344388.InnerMoment
end
