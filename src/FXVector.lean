import FXCrop
namespace A344388.FineRun
open Fixed PackedTaylor FinalFine
theorem acc_eq_at (c:ℕ→Column)(h:ℕ→Box)(v:ℕ→CutValues)(p:ℕ)(hp:p<897)
 (ok:∀k,k<335→hit k (p+4096)→v k=sliceC k (assess c k (pkh h 0) (pkh h 1))):
 vacc c h v p=acc c h p:=by
 apply congrArg (fun w=>sub w (sub (hm h (p+4466)) (exactInt E 4)))
 apply addNcongr
 intro k hk
 by_cases z:hit k (p+4096)
 · exact vecPick c v p k _ _ hp (ok k hk z)
 · simp only [vectorPick,pick,if_neg z]
theorem vectorKernelRow (c:ℕ→Column)(hc:∀j,j<5074→authentic j (c j))(h:ℕ→Box)
 (hh:∀w,w<5981→(ha w).ok=true ∧ h w=hv w)(v:ℕ→CutValues)
 (B:∀a∈Set.Icc 0 (Real.pi/2),|High.hr a|≤1)(p:ℕ)(hp:p<897)
 (ok:∀k,k<335→hit k (p+4096)→v k=sliceC k (assess c k (pkh h 0) (pkh h 1)))
 (gate:gPass (vacc c h v p)=true):
 |(∑j∈Finset.range 5085,fineW j*Low.realData (param (iFine p)) High.normG (fineV j))-
 High.Kreal High.hr (Real.exp (param (iFine p)))-PackedTaylor.lbda|≤503/10^11:=by
 rw [acc_eq_at c h v p hp ok] at gate
 exact kernelRow c hc h hh B p hp gate
#print axioms vectorKernelRow
#print axioms crop_digit
#print axioms acc_eq
end A344388.FineRun
