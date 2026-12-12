import FXConv
import FXFold
namespace A344388.FineRun
open FoldAt Fixed PackedTaylor FinalFine Finset
theorem glueOrd (q:ℕ)(f:ℕ→ℕ)(a m n:ℕ):pack q f a (m+n)=
 pack q f a m+(pack q f (a+m) n<<<(q*m)):=by
 rw [pack_eq,pack_eq,pack_eq,cat,Nat.shiftLeft_eq,Nat.pow_mul,Nat.mul_comm (sumD _ _ _ _)]
def bitSeg (q:ℕ)(c:ℕ→Column)(k r a n:ℕ):ℕ:=pack q (fun j=>proj r (ap c k j)) a n
lemma bitGlue (q:ℕ)(c:ℕ→Column)(k r a m n:ℕ):bitSeg q c k r a (m+n)=bitSeg q c k r a m+
 (bitSeg q c k r (a+m) n<<<(q*m)):=glueOrd .. 
def packedExt (k r b:ℕ):ℕ:=
 fallback r*geo (2^200) (edgeL k)+(2^200)^(edgeL k)*(b+(2^200)^(edgeU k-edgeL k)*
 (fallback r*geo (2^200) (5085-edgeU k)))
def massExt (k r b:ℕ):ℕ:=fallback r*edgeL k+b+fallback r*(5085-edgeU k)
lemma extendPack (c:ℕ→Column)(k r z:ℕ)
 (h:bitSeg 200 c k r (edgeL k) (edgeU k-edgeL k)=z):pka c k r=packedExt k r z:=by
 change packedExt k r (bitSeg 200 c k r _ _)=_
 rw[h]
lemma extendMass (c:ℕ→Column)(k r z:ℕ)
 (h:bitSeg 0 c k r (edgeL k) (edgeU k-edgeL k)=z):msa c k r=massExt k r z:=by
 change massExt k r (bitSeg 0 c k r _ _)=_
 rw[h]
#print axioms bitGlue
#print axioms extendPack
end A344388.FineRun
