import FXCol
namespace A344388.FineRun
structure Column where
 data : Lit
 k0 : ℕ
 count : ℕ
 value : ℕ
 deriving Repr,DecidableEq
def valid : ℕ→List Column→Bool
| _,[]=>true
| j,c::cs=>decide (lite j=c.data) && decide (colSeed c.data c.k0 c.count=c.value) && valid (j+1) cs
theorem valid_get (j:ℕ)(cs:List Column)(h:valid j cs=true)(t:Fin cs.length):
 colSeed (lite (j+t.val)) cs[t].k0 cs[t].count=cs[t].value:=by
 induction cs generalizing j with
 | nil=>exact Fin.elim0 t
 | cons x xs ih=>
   have hh:=h
   simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hh
   rcases t with ⟨i,hi⟩
   cases i with
   | zero=>simpa [hh.1.1] using hh.1.2
   | succ q=>
    have hq:q<xs.length:=by simpa using hi
    have eq:=ih (j+1) hh.2 ⟨q,hq⟩
    change colSeed (lite ((j+1)+q)) xs[q].k0 xs[q].count=xs[q].value at eq
    change colSeed (lite (j+(q+1))) xs[q].k0 xs[q].count=xs[q].value
    simpa only [Nat.succ_eq_add_one,Nat.add_right_comm j 1,Nat.add_assoc] using eq
#print axioms valid_get
end A344388.FineRun

