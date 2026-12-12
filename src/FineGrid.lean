import FinePoisson
namespace A344388.FineRun
open Real Finset A344388.Fixed A344388.High A344388.Low A344388.Poisson
noncomputable def fineW (j:ℕ):ℝ:=(wInt 5056 j:ℝ)/(128*A344388.Cert.D)
noncomputable def fineV (j:ℕ):ℝ:=param (sampleIx j 1)
noncomputable def basisA (j k:ℕ):ℝ:=fineW j*normG*exp (fineV j)*prob (exp (fineV j)) k
noncomputable def basisR (i:ℤ)(k:ℕ):ℝ:=2*weight k*prob (exp (param i)) k
noncomputable def basisH (v s:ℝ):ℝ:=4+Kreal hr (exp (v-s))
lemma fineW_cap (j:ℕ): |fineW j|≤1/16:=by
 have h:=Separable.weights_budget 5056 j
 change |(wInt 5056 j:ℝ)/(128*A344388.Cert.D)|≤_
 push_cast at h
 rw [show (4:ℝ)*(wInt 5056 j)/(128*A344388.Cert.D)=4*((wInt 5056 j)/(128*(A344388.Cert.D:ℝ))) by ring,abs_mul,abs_of_pos (by norm_num:0<(4:ℝ))] at h
 linarith
lemma fineV_cap {j:ℕ}(hj:j<5085): fineV j ≤ 4:=by
 unfold fineV param sampleIx;push_cast
 have h:(j:ℝ)≤5084:=by exact_mod_cast (show j≤5084 by omega)
 linarith
theorem fine_separated (i:ℤ)(hloI : (-526 : ℤ) ≤ i) (hupI : i ≤ 370)
 (hb:∀q∈Set.Icc 0 (π/2) , |hr q|≤1):
 |(∑j∈range 5085,fineW j*realData (param i) normG (fineV j))-
  ∑k∈range 335,basisR i k*((∑j∈range 5085,basisA j k*basisH (fineV j) (param i))+
          (param i-4)*(∑j∈range 5085,basisA j k))|≤525/10^17:=by
 have hlo:(-526:ℝ)≤ i:=by exact_mod_cast hloI
 have hup:(i:ℝ)≤370:=by exact_mod_cast hupI
 have x:=finite_rows 5085 (param i) fineV fineW (by unfold param;linarith)
    (by unfold param;linarith) (fun _ hj=>fineV_cap hj) (fun j _=>fineW_cap j) hb
 have eq0:(∑j∈range 5085,(fineW j*normG*exp (fineV j)*(param i+Kreal hr (exp (fineV j-param i))))*
           terms 335 (exp (fineV j)) (exp (param i))) =
       ∑k∈range 335,basisR i k*((∑j∈range 5085,basisA j k*basisH (fineV j) (param i))+
          (param i-4)*(∑j∈range 5085,basisA j k)):=by
   simp only [terms, Finset.mul_sum]
   rw [Finset.sum_comm]
   apply sum_congr rfl;intro k hk
   simp only [mul_add,Finset.mul_sum]
   rw [←Finset.sum_add_distrib]
   apply sum_congr rfl;intro j hj; simp only [basisR,basisA,basisH];ring
 rw [←eq0];exact x.trans (by norm_num)
#print axioms fine_separated
end A344388.FineRun
