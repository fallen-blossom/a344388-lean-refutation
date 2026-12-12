import FXJoinedQuadrature
open Finset Set MeasureTheory Complex
open scoped Interval
noncomputable section
namespace A344388.InnerMoment
open A344388.Cert A344388.Fixed
theorem real_quad (f:ℝ→ℝ): qC (fun x=>((f x:ℝ):ℂ))=(quad f:ℂ):=by
 unfold qC quad;push_cast;rfl

theorem real_single {a h e:ℝ}(hh:0<h)(F:ℂ→ℂ)(f:ℝ→ℝ)(cf:Continuous f)(hf:∀t:ℝ,F (t:ℂ)=(f t:ℂ))
 (err:∀x:ℝ,x∈Set.Icc 0 1 → ‖F ((a:ℂ)+(h:ℂ)*(x:ℂ))-filled a h hh F x‖≤e):
 |(∫x in (0:ℝ)..1,f (a+h*x))-quad (fun x=>f (a+h*x))|≤e:=by
 have comp:(fun x:ℝ=>F ((a:ℂ)+(h:ℂ)*(x:ℂ)))=fun x:ℝ=>(f (a+h*x):ℂ):=by
  funext x;rw[←Complex.ofReal_mul,←Complex.ofReal_add,hf]
 have H:Continuous (fun x:ℝ=>F ((a:ℂ)+(h:ℂ)*(x:ℂ))) :=by rw[comp];exact Complex.continuous_ofReal.comp (cf.comp (by fun_prop))
 have G:=integrated_error hh F H err
 change ‖(∫x in (0:ℝ)..1,(fun x:ℝ=>F ((a:ℂ)+(h:ℂ)*(x:ℂ))) x) - qC (fun x=>F ((a:ℂ)+(h:ℂ)*(x:ℂ)))‖≤e at G
 rw[comp,real_quad,intervalIntegral.integral_ofReal,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at G
 exact G

def arg (a h:ℝ)(j:ℕ):ℝ:=a+((j:ℝ)-14)*h
def left (a h:ℝ)(j:ℕ):ℝ:=a+(j:ℝ)*h

theorem quad_to_interp (f:ℝ→ℝ)(a h:ℝ)(i:ℕ):
 quad (fun t=>f (left a h i+h*t))=
 (∫x in (0:ℝ)..1,interp
  (fun r=>f (arg a h (i+(14-r.val))))
  (fun r=>f (arg a h (i+(15+r.val)))) x):=by
 rw[integral_interp];unfold quad
 apply sum_congr rfl;intro r _
 have h0:r.val≤14:=by omega
 have hl:left a h i+h*(-(r.val:ℝ))=arg a h (i+(14-r.val)):=by
  unfold left arg;rw[Nat.cast_add,Nat.cast_sub h0];push_cast;ring
 have hr:left a h i+h*((r.val:ℝ)+1)=arg a h (i+(15+r.val)):=by unfold left arg;push_cast;ring
 dsimp only;rw[hl,hr]

theorem global_error (N:ℕ)(a h e:ℝ)(hh:0<h)(f:ℝ→ℝ)(cf:Continuous f)
 (err:∀i∈range N,|(∫x in (0:ℝ)..1,f (left a h i+h*x))-quad (fun x=>f (left a h i+h*x))|≤e):
 |(∫x in a..a+(N:ℝ)*h,f x)-
 (∑j∈range (N+29),h*(wInt N j:ℝ)/(D:ℝ)*f (arg a h j))|≤(N:ℝ)*h*e:=by
 have cell (i:ℕ):
  (∫ x in left a h i..left a h (i+1),f x) = h*(∫x in (0:ℝ)..1,f (left a h i+h*x)):=by
  have q:=intervalIntegral.smul_integral_comp_add_mul (a:=0) (b:=1) f h (left a h i)
  simp only[smul_eq_mul,mul_zero,add_zero,mul_one] at q
  rw[show left a h (i+1)=left a h i+h by unfold left;push_cast;ring];exact q.symm
 have rangeSum: (∫x in a..a+(N:ℝ)*h,f x)= ∑i∈range N,h*(∫x in (0:ℝ)..1,f (left a h i+h*x)):=by
  have q:=intervalIntegral.sum_integral_adjacent_intervals (a:=left a h) (n:=N) (f:=f) (μ:=volume) (fun j _=>cf.intervalIntegrable _ _)
  rw[←Finset.sum_congr rfl (fun i (_:i∈range N)=>cell i)]
  simpa [left] using q.symm
 rw[rangeSum,←table_is_integral N h (fun j=>f (arg a h j)),←sum_sub_distrib]
 apply le_trans (Finset.abs_sum_le_sum_abs _ _)
 calc
  _ ≤ ∑_i∈range N,h*e:=by
    apply sum_le_sum;intro i hi;rw[←quad_to_interp,←mul_sub,abs_mul,abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left (err i hi) hh.le
  _ = _ :=by simp;ring
#print axioms real_single
#print axioms global_error
end A344388.InnerMoment
end
