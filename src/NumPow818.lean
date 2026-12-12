import PackLink
namespace A344388.EndToEnd
open PackedTaylor
def oldPow818 (a n:Nat):Nat:=@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) a n
lemma natStdPow818 (a n:Nat):(a^n:Nat)=oldPow818 a n:=by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ,ih];rfl
lemma shiftCast818 (a h v:Nat) (H:((a*h) >>> (168*1292))%(@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) 2 (168*818))=v):((a*h) >>> (dg*1292))%2^(dg*818)=v:=by
  rw [natStdPow818]; exact H

end A344388.EndToEnd
