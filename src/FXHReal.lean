import FXHNodes
import FXColSem
import FXFinalFine
namespace A344388.FineRun
open Fixed PackedTaylor Poisson Real High
theorem h120_encl (j:ℕ)(hj:j<5981)(ok:(ha j).ok=true)
 (hc:∀a∈Set.Icc 0 (π/2),|hr a|≤1):encl E (hv j) (FinalFine.hreal j):=by
 let i:=sampleIx j 1 - 370
 have S:0<H120:=by decide +kernel
 have q:=kC_sound S (xok S i) ok
 have b:=shrink_ok q (by decide +kernel:0<(2:ℤ)^52)
   (by decide +kernel:H120=2^52*E)
 have ab:=add_encl (exact_encl E 4) b
 have hi: param i≤8:=by
   unfold param;change (↑(sampleIx j 1 - 370):ℝ)/128≤8
   unfold sampleIx;push_cast
   have jj:(j:ℝ)≤5980:=by exact_mod_cast (show j≤5980 by omega)
   linarith
 have f:=SafePack.basisH_abs (param i) 0 (by simpa using hi) hc
 simp only [basisH,sub_zero] at f
 have e:0≤(E:ℝ):=by exact_mod_cast epos.le
 have sc:=SafePack.clamp_sound ab (show ((0:ℤ):ℝ)≤(E:ℝ)*(4+Kreal hr (exp (param i))) by
     simpa using mul_nonneg e f.1)
   (show (E:ℝ)*(4+Kreal hr (exp (param i)))≤((16*E:ℤ):ℝ) by
      push_cast;rw [mul_comm (16:ℝ)];exact mul_le_mul_of_nonneg_left f.2 e)
 exact sc
#print axioms h120_encl
end A344388.FineRun
