import FXGlobalQuad
import FXInnerMesh
open Real Finset Complex MeasureTheory Set
noncomputable section
namespace A344388.InnerGauss
open A344388.InnerMoment A344388.High A344388.Low A344388.Fixed A344388.Cert
lemma cont_data (s:ℝ):Continuous (realData s normG):=by
 have h:Continuous (fun t:ℝ=>LowContour.realFold s (Real.exp t)*Real.exp t):=
  ((LowContour.realFold_continuous s).comp Real.continuous_exp).mul Real.continuous_exp
 exact h.congr fun t=>(LowContour.realData_eq_fold s t).symm
lemma param_real {a h s:ℝ}(hh:0<h){e:ℝ}
 (H:∀x:ℝ,x∈Set.Icc 0 1 → ‖inner s ((a+h*x:ℝ):ℂ) -
 ∑i∈nodes a h hh,LowContour.fillWeight (nodes a h hh) ((a+h*x:ℝ):ℂ) i*inner s i‖≤e):
 |(∫x in (0:ℝ)..1,realData s normG (a+h*x))-quad (fun x=>realData s normG (a+h*x))|≤ e:=by
 apply real_single hh (inner s) _ (cont_data s) (inner_real s)
 intro x hx
 simpa only [filled,Complex.ofReal_add,Complex.ofReal_mul] using H x hx

lemma coarse_physical_cell {a s:ℝ}(hs:-32≤s)(hr:Real.exp s≤1/32)(ha:a+1/64≤7/2):
 |(∫x in (0:ℝ)..1,realData s normG (a+1/32*x))-quad (fun x=>realData s normG (a+1/32*x))|≤3/10^12:=by
 apply param_real (a:=a) (h:=(1/32:ℝ)) (s:=s) (e:=3/10^12) (by norm_num);intro x hx
 have h:|a+1/32*x-(a+1/64)|≤1/64:=by rw[abs_le];constructor <;> linarith[hx.1,hx.2]
 unfold nodes
 rw[show (1/32:ℝ)/2=1/64 by norm_num]
 exact (coarse_panel hs hr ha h).le

lemma fine_physical_cell {a s:ℝ}(hs:-5≤s)(hr:(Real.exp s)^2≤328)(ha:a+1/256≤7/2):
 |(∫x in (0:ℝ)..1,realData s normG (a+1/128*x))-quad (fun x=>realData s normG (a+1/128*x))|≤11/10^14:=by
 apply param_real (a:=a) (h:=(1/128:ℝ)) (s:=s) (e:=11/10^14) (by norm_num);intro x hx
 have h:|a+1/128*x-(a+1/256)|≤1/256:=by rw[abs_le];constructor <;> linarith[hx.1,hx.2]
 unfold nodes
 rw[show (1/128:ℝ)/2=1/256 by norm_num]
 exact (fine_panel hs hr ha h).le
#print axioms coarse_physical_cell
#print axioms fine_physical_cell
end A344388.InnerGauss
end
