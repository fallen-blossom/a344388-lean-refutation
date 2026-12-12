import FXNodesReady
import RealTails
open Real MeasureTheory A344388
namespace A344388.InnerGauss
open High Low Fixed PackedTaylor
theorem low_closed (s:ℝ)(hs:s∈Set.Icc (-31:ℝ) (Real.log 16)):
 |(∫v:ℝ,realData s normG v)-Kreal hr (Real.exp s)-lbda|<23/10^9:=by
 apply LowContour.lowGlobalWithTail lbda (by norm_num[lbda]) _ _ hs
 · intro p hp
   have e:param (-4024+4*(p:ℤ))=(-4024:ℝ)/128+(p:ℝ)/32:=by unfold param;push_cast;ring
   simpa only [e] using node_coarse p hp
 · intro p hp
   let i:ℤ:= -526+(p:ℤ)
   have hl:(-526:ℤ) ≤ i:=by unfold i;omega
   have hu:i ≤ 370:=by unfold i;omega
   have e:param i=(-526:ℝ)/128+(p:ℝ)/128:=by unfold param i;push_cast;ring
   simpa only [e] using node_fine i hl hu
#print axioms low_closed
end A344388.InnerGauss
