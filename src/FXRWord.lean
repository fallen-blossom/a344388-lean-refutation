import FXFold
import FXConv
namespace A344388.FoldAt
open Finset
def rpack (q:ℕ)(f:ℕ→ℕ)(a n:ℕ):ℕ:=pack q (fun j=>f (a+(n-1-j))) 0 n
lemma rp_as_sum (q:ℕ)(f:ℕ→ℕ)(a n:ℕ):rpack q f a n=∑i∈range n,f (a+i)*(2^q)^(n-1-i):=revPack_eq q n (fun j=>f (a+j))
theorem rpGlue (q:ℕ)(f:ℕ→ℕ)(a m n:ℕ):rpack q f a (m+n)=rpack q f a m * (2^q)^n+rpack q f (a+m) n:=by
 rw [rp_as_sum,rp_as_sum,rp_as_sum,sum_range_add,sum_mul]
 congr 1
 · apply sum_congr rfl;intro i hi;have z:=mem_range.mp hi
   rw [show m+n-1-i=(m-1-i)+n by omega,pow_add,mul_assoc]
 · apply sum_congr rfl;intro i hi;have z:=mem_range.mp hi
   rw [show m+n-1-(m+i)=n-1-i by omega,Nat.add_assoc]
#print axioms rpGlue
end A344388.FoldAt
namespace A344388.FineRun
open A344388.FoldAt
def rword (h:ℕ→A344388.Fixed.Box)(t a n:ℕ):ℕ:=rpack 200 (fun j=>proj t (hm h j)) a n
lemma rword_join (h:ℕ→A344388.Fixed.Box)(t a m n:ℕ):rword h t a (m+n)=
 rword h t a m*FinalFine.D^n+rword h t (a+m) n:=rpGlue .. 
theorem pkhIsWord (h:ℕ→A344388.Fixed.Box)(t:ℕ):pkh h t=rword h t 0 5981:=by
 unfold pkh rword rpack;simp only [zero_add]
#print axioms rword_join
end A344388.FineRun
