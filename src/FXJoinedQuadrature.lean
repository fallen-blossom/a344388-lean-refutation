import FXCardQuad
import FXCompositeRule
import OuterMeshWithWeight
open Finset Set Complex MeasureTheory
open scoped Interval
noncomputable section
namespace A344388.InnerMoment
open LowContour
def nodes (a h:ℝ)(hh:0<h):Finset ℂ:=joinedNodes (meshRadii h hh) ((a+h/2:ℝ):ℂ)
theorem nodes_card (a h:ℝ)(hh:0<h):(nodes a h hh).card=30:=by
 classical
 let A:=meshRadii h hh
 let c:ℂ:=((a+h/2:ℝ):ℂ)
 have disj:Disjoint (A.map (positiveNode c)) (A.map (negativeNode c)):=by
  rw[Finset.disjoint_left];intro z h h'
  obtain ⟨u,hu,es⟩:=Finset.mem_map.mp h
  obtain ⟨v,hv,et⟩:=Finset.mem_map.mp h'
  have eq:c+(u:ℂ)=c-(v:ℂ):=es.trans et.symm
  have eq':(u:ℂ)=-(v:ℂ):=by rw[sub_eq_add_neg] at eq;exact add_left_cancel eq
  have e:u= -v:=by exact_mod_cast eq'
  linarith[(meshRadii_pos hh hu).1,(meshRadii_pos hh hv).1]
 change (A.map (positiveNode c) ∪ A.map (negativeNode c)).card=30
 rw[Finset.card_union_of_disjoint disj,Finset.card_map,Finset.card_map]
 simp [A,meshRadii]
lemma rad_mem {r:Fin 15}{h:ℝ}(hh:0<h):((r.val:ℝ)+1/2)*h∈meshRadii h hh:=by
 apply Finset.mem_map.mpr;exact ⟨r.val,Finset.mem_range.mpr r.isLt,rfl⟩
lemma nodes_left (a h:ℝ)(hh:0<h)(r:Fin 15):
  (a:ℂ)+(h:ℂ)*((-(r.val:ℝ):ℝ):ℂ)∈nodes a h hh:=by
 unfold nodes joinedNodes;apply Finset.mem_union_right;apply Finset.mem_map.mpr
 refine ⟨_,rad_mem (r:=r) hh,?_⟩
 change (((a+h/2:ℝ):ℂ)-(((r.val:ℝ)+1/2)*h:ℝ):ℂ)=_
 push_cast;ring
lemma nodes_right (a h:ℝ)(hh:0<h)(r:Fin 15):
  (a:ℂ)+(h:ℂ)*(((r.val:ℝ)+1:ℝ):ℂ)∈nodes a h hh:=by
 unfold nodes joinedNodes;apply Finset.mem_union_left;apply Finset.mem_map.mpr
 refine ⟨_,rad_mem (r:=r) hh,?_⟩
 change (((a+h/2:ℝ):ℂ)+(((r.val:ℝ)+1/2)*h:ℝ):ℂ)=_
 push_cast;ring
def filled (a h:ℝ)(hh:0<h)(F:ℂ→ℂ)(x:ℝ):ℂ:=
 ∑i∈nodes a h hh, fillWeight (nodes a h hh) ((a:ℂ)+(h:ℂ)*(x:ℂ)) i*F i
theorem actual_panel_quadrature (a h:ℝ)(hh:0<h)(F:ℂ→ℂ):
 (∫x in (0:ℝ)..1, filled a h hh F x) = qC (fun x=>F ((a:ℂ)+(h:ℂ)*(x:ℂ))):=
 actual_card_quad _ F _ _ (nodes_card a h hh) (nodes_left a h hh) (nodes_right a h hh)
lemma cont_filled (a h:ℝ)(hh:0<h)(F:ℂ→ℂ): Continuous (filled a h hh F):=by
 let P:=Lagrange.interpolate (nodes a h hh) id F
 have cp:Continuous (fun x:ℝ=>P.eval ((a:ℂ)+(h:ℂ)*(x:ℂ))) :=P.continuous.comp (by fun_prop)
 apply cp.congr; intro x; exact card_poly (nodes a h hh) F _
theorem integrated_error {a h e:ℝ}(hh:0<h)(F:ℂ→ℂ)
 (H:Continuous fun x:ℝ=>F ((a:ℂ)+(h:ℂ)*(x:ℂ)))
 (err:∀x:ℝ,x∈Set.Icc 0 1 → ‖F ((a:ℂ)+(h:ℂ)*(x:ℂ))- filled a h hh F x‖≤e):
 ‖(∫x in (0:ℝ)..1,F ((a:ℂ)+(h:ℂ)*(x:ℂ))) - qC (fun x=>F ((a:ℂ)+(h:ℂ)*(x:ℂ)))‖≤e:=by
 rw[←actual_panel_quadrature a h hh F,←intervalIntegral.integral_sub (H.intervalIntegrable 0 1) ((cont_filled a h hh F).intervalIntegrable 0 1)]
 have p:=intervalIntegral.norm_integral_le_of_norm_le_const (C:=e) (a:=0) (b:=1)
   (f:=fun x:ℝ=>F ((a:ℂ)+(h:ℂ)*(x:ℂ))-filled a h hh F x) (fun x hx=>err x (by
      rw[Set.uIoc_of_le (by norm_num : (0:ℝ)≤1)] at hx
      exact ⟨hx.1.le,hx.2⟩))
 simpa using p
#print axioms actual_panel_quadrature
#print axioms integrated_error
end A344388.InnerMoment
end
