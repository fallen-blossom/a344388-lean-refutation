import FXCol
set_option exponentiation.threshold 3000
namespace A344388.FineRun
open Fixed PackedTaylor
def H120:ℤ:=2^120
def ha (j:ℕ):Checked:=
 kC H120 (X H120 (sampleIx j 1 - 370))
def hv (j:ℕ):Box:=clip 0 (16*E) (add (exactInt E 4) (shrink (ha j).box (2^52)))
def hcode (j:ℕ):ℕ:=(hv j).lo.toNat + ((hv j).hi.toNat <<<75)
def hcalc (j:ℕ):ℕ→Bool×ℕ
| 0=>(true,0)
| n+1=>let (ok,z):=hcalc (j+1) n
       ((ha j).ok && ok,hcode j+(z<<<150))
theorem hcode_small (j:ℕ): hcode j < 2^150:=by
 have e:0≤(16*E:ℤ):=by decide +kernel
 have vl:(hv j).lo≤16*E:=by change max 0 (min (16*E) _)≤16*E;omega
 have vu:(hv j).hi≤16*E:=by change max 0 (min (16*E) _)≤16*E;omega
 have l:=Int.toNat_le_toNat vl;have h:=Int.toNat_le_toNat vu
 have u:(16*E).toNat=4722366482869645213696:=by decide +kernel
 rw [u] at l h;unfold hcode;rw[Nat.shiftLeft_eq];omega
theorem hextract (j n t:ℕ)(HT:t<n)(hg:(hcalc j n).1=true):
 (ha (j+t)).ok=true ∧ ((hcalc j n).2/(2^150)^t)%(2^150)=hcode (j+t):=by
 induction n generalizing j t with
 | zero=>omega
 | succ n ih=>
  have hh: (ha j).ok=true ∧ (hcalc (j+1) n).1=true:=by
    have h0:((ha j).ok && (hcalc (j+1) n).1)=true:=hg
    simpa only [Bool.and_eq_true] using h0
  have eq:(hcalc j (n+1)).2=hcode j+((hcalc (j+1) n).2<<<150):=rfl
  cases t with
  | zero=>rw [Nat.add_zero];exact ⟨hh.1,by rw [eq,Nat.pow_zero,Nat.div_one,Nat.shiftLeft_eq,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (hcode_small j)]⟩
  | succ t=>
    have h:=ih (j+1) t (by omega) hh.2
    rw [show j+(t+1)=j+1+t by omega]
    refine ⟨h.1,?_⟩
    rw [Nat.pow_succ,Nat.mul_comm (_^t),←Nat.div_div_eq_div_mul,eq,Nat.shiftLeft_eq,Nat.add_mul_div_right _ _ (show 0<(2^150:ℕ) by decide +kernel),Nat.div_eq_of_lt (hcode_small j),Nat.zero_add]
    exact h.2
#print axioms hextract
end A344388.FineRun

