import FXProd
namespace A344388.FineRun
def lpBand (k:ℕ):ℕ:=(bands[k]!).1
def rpBand (k:ℕ):ℕ:=(bands[k]!).2
def bandC (k:ℕ):Bool:=decide (lpBand k≤lpBand (k+1) ∧ rpBand k≤rpBand (k+1))
def asc : List (Nat×Nat)→Bool
| []=>true
| [_]=>true
| x::y::xs=>decide (x.1≤y.1 ∧ x.2≤y.2) && asc (y::xs)
theorem verifiedAsc : asc bands.toList=true:=by decide +kernel
lemma adjacent (xs:List (Nat×Nat))(h:asc xs=true)(k:ℕ)(hk:k+1<xs.length):
 xs[k].1≤xs[k+1].1 ∧ xs[k].2≤xs[k+1].2:=by
 induction xs generalizing k with
 | nil=>simp at hk
 | cons x ys ih=>
   cases ys with
   | nil=>simp at hk
   | cons y ys=>
    change (decide (x.1≤y.1 ∧ x.2≤y.2) && asc (y::ys))=true at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    cases k with
    | zero=>exact h.1
    | succ k=>exact ih h.2 k (by simpa using hk)
theorem sc {k:ℕ}(h:k<334):lpBand k≤lpBand (k+1) ∧ rpBand k≤rpBand (k+1):=by
 have z:bands.size=335:=by decide +kernel
 have ht:k+1<bands.toList.length:=by simp [z];omega
 have u:=adjacent bands.toList verifiedAsc k ht
 unfold lpBand rpBand
 have h1:k<bands.size:=by omega
 have h2:k+1<bands.size:=by omega
 simpa only [getElem!_pos bands k h1,getElem!_pos bands (k+1) h2,Array.getElem_toList] using u
theorem mon {a b:ℕ}(h:a≤b)(hb:b<335):lpBand a≤lpBand b ∧ rpBand a≤rpBand b:=by
 induction b with
 | zero=>
   have z:a=0:=by omega
   rw [z]
   exact ⟨Nat.le_refl _,Nat.le_refl _⟩
 | succ b ih=>
   by_cases z:a=b+1
   · subst a;exact ⟨Nat.le_refl _,Nat.le_refl _⟩
   · have u:=ih (by omega) (by omega)
     have d:=sc (by omega:b<334)
     exact ⟨Nat.le_trans u.1 d.1,Nat.le_trans u.2 d.2⟩
def correctK (j:ℕ)(c:Column):Bool:=
 decide ((c.k0=0 ∨ (c.k0-1<335 ∧ rpBand (c.k0-1)<j)) ∧
     (335≤c.k0+c.count ∨ j<lpBand (c.k0+c.count)))
def boundaries (a:ℕ) : List Column→Bool
| []=>true
| c::cs=>correctK a c && boundaries (a+1) cs
lemma atBoundary (j:ℕ)(cs:List Column)(h:boundaries j cs=true)(t:Fin cs.length):
 correctK (j+t.val) cs[t]=true:=by
 induction cs generalizing j with
 | nil=>exact Fin.elim0 t
 | cons x xs ih=>
   change (correctK j x && boundaries (j+1) xs)=true at h
   simp only [Bool.and_eq_true] at h
   rcases t with ⟨i,hi⟩
   cases i with
   | zero=>simpa using h.1
   | succ t=>
     have ht:t<xs.length:=by simpa using hi
     have u:=ih (j+1) h.2 ⟨t,ht⟩
     change correctK (j+1+t) xs[t]=true at u
     change correctK (j+(t+1)) xs[t]=true
     simpa only [Nat.add_right_comm j 1,Nat.add_assoc] using u
lemma goodRange (j k:ℕ)(hk:k<335)(c:Column)(h:correctK j c=true)(L:lpBand k≤j)(R:j≤rpBand k):
 c.k0≤k ∧ k<c.k0+c.count:=by
 have hh:=h;unfold correctK at hh;rw [decide_eq_true_eq] at hh
 constructor
 · rcases hh.1 with z|⟨hl,hr⟩
   · omega
   · by_contra ne;have lo:k≤c.k0-1:=by omega
     have z:=(mon lo hl).2;omega
 · rcases hh.2 with h|h
   · omega
   · by_contra ne;have lb:c.k0+c.count≤k:=by omega
     have z:=(mon lb hk).1;omega
theorem maxR (k:ℕ)(hk:k<335):rpBand k<5074:=by
 have h:rpBand k≤rpBand 334:=(mon (by omega) (by decide:334<335)).2
 have d:rpBand 334=5073:=by decide +kernel
 omega
#print axioms goodRange
end A344388.FineRun
