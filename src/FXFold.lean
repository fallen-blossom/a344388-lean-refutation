import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
namespace A344388.FoldAt
open Finset
def sumD (D:ℕ)(f:ℕ→ℕ)(a n:ℕ):ℕ:=∑i∈range n,f (a+i)*D^i
def pack (shift:ℕ)(f:ℕ→ℕ)(a:ℕ):ℕ→ℕ
| 0=>0
| n+1=>f a+(pack shift f (a+1) n<<<shift)
theorem pack_eq (q:ℕ)(f:ℕ→ℕ)(a n:ℕ):
 pack q f a n=sumD (2^q) f a n:=by
 induction n generalizing a with
 | zero=>simp [pack,sumD]
 | succ n ih=>
   rw [pack,Nat.shiftLeft_eq,ih]
   unfold sumD
   rw [Finset.sum_range_succ',Finset.sum_mul]
   simp only [zero_add,add_zero,pow_zero,mul_one,Nat.add_succ,Nat.succ_add,←Nat.add_assoc, Nat.add_comm _ 1,pow_succ,mul_assoc]
   omega
theorem cat (D:ℕ)(f:ℕ→ℕ)(a m n:ℕ):
 sumD D f a (m+n)=sumD D f a m+D^m*sumD D f (a+m) n:=by
 unfold sumD
 rw [Finset.sum_range_add,Finset.mul_sum]
 congr 1
 apply sum_congr rfl
 intro i _
 simp only [add_assoc, pow_add]
 ring
def geo (D n:ℕ):ℕ:=(D^n-1)/(D-1)
theorem geo_mul (D n:ℕ)(h:1<D):geo D n=∑i∈range n,D^i:=by
 have u:=Nat.geomSum_eq h n
 exact u.symm
theorem flat (D:ℕ)(f:ℕ→ℕ)(a n c:ℕ)(hd:1<D)
 (h:∀j,a≤j→j<a+n→f j=c):sumD D f a n=c*geo D n:=by
 rw [geo_mul _ _ hd,Finset.mul_sum];unfold sumD
 exact sum_congr rfl fun j hj=>by rw [h (a+j) (by omega) (by have z:=mem_range.mp hj;omega)]
def piece (q:ℕ)(f:ℕ→ℕ)(n l u c:ℕ):ℕ:=
 c*geo (2^q) l+(2^q)^l*(pack q f l (u-l)+(2^q)^(u-l)*(c*geo (2^q) (n-u)))
theorem piece_eq (q:ℕ)(f:ℕ→ℕ)(n l u c:ℕ)(hl:l≤u)(hu:u≤n)(hq:1<2^q)
 (out:∀j,j<n→(j<l∨u≤j)→f j=c):piece q f n l u c=sumD (2^q) f 0 n:=by
 have nEq:n=l+((u-l)+(n-u)):=by omega
 conv_rhs => rw [nEq,cat,cat]
 rw [Nat.zero_add,show l+(u-l)=u by omega]
 unfold piece
 rw [pack_eq,flat _ _ 0 l c hq (fun j _ z=>out j (by omega) (.inl (by omega))),
       flat _ _ u (n-u) c hq (fun j lo hi=>out j (by omega) (.inr lo))]
#print axioms piece_eq
def pieceMass (f:ℕ→ℕ)(n l u c:ℕ):ℕ:=c*l+pack 0 f l (u-l)+c*(n-u)
theorem pieceMass_eq (f:ℕ→ℕ)(n l u c:ℕ)(hl:l≤u)(hu:u≤n)
 (out:∀j,j<n→(j<l∨u≤j)→f j=c):pieceMass f n l u c=∑i∈range n,f i:=by
 have split0: (∑i∈range n,f i)=sumD 1 f 0 n:=by simp [sumD]
 rw [split0]
 have nEq:n=l+((u-l)+(n-u)):=by omega
 conv_rhs => rw [nEq,cat,cat]
 rw [Nat.zero_add,show l+(u-l)=u by omega]
 have fl (a t:ℕ)(hh:∀i<t,f (a+i)=c):sumD 1 f a t=c*t:=by
   unfold sumD
   calc _=∑_i∈range t,c:=sum_congr rfl fun i hi=>by rw [hh i (mem_range.mp hi)];simp
        _=c*t:=by simp [mul_comm]
 rw [fl 0 l (fun i hi=>out (0+i) (by omega) (.inl (by omega))),
     fl u (n-u) (fun i hi=>out (u+i) (by omega) (.inr (by omega)))]
 simp only [pieceMass,pack_eq,one_pow,one_mul,pow_zero]
 omega
theorem revPack_eq (q n:ℕ)(f:ℕ→ℕ):pack q (fun i=>f (n-1-i)) 0 n=∑i∈range n,f i*(2^q)^(n-1-i):=by
 rw [pack_eq];unfold sumD;simp only [zero_add]
 apply sum_bij' (fun i _=>n-1-i) (fun i _=>n-1-i)
 · simp only [mem_range];omega
 · simp only [mem_range];omega
 · simp only [mem_range];omega
 · simp only [mem_range];omega
 · intro i hi;rw [show n-1-(n-1-i)=i by have z:=mem_range.mp hi;omega]
#print axioms pieceMass_eq
#print axioms revPack_eq
end A344388.FoldAt
