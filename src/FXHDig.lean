import FXHNodes
namespace A344388.FineRun
open Fixed PackedTaylor
def digitH (z:ℕ):Box:=⟨(z % (2^75):ℕ),(z / (2^75):ℕ)⟩
lemma digit_generic (l u:ℕ)(hl:l<2^75):
 digitH (l+(u<<<75))=⟨l,u⟩:=by
 unfold digitH
 rw [Nat.shiftLeft_eq,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hl,Nat.add_mul_div_right _ _ (show 0<2^75 by decide +kernel),Nat.div_eq_of_lt hl,Nat.zero_add]
lemma digit_code (w:ℕ):digitH (hcode w)=hv w:=by
 have e:0≤16*E:=by decide +kernel
 have p:0≤(hv w).lo:=by change 0≤max 0 _;omega
 have q:0≤(hv w).hi:=by change 0≤max 0 _;omega
 have l:(hv w).lo≤16*E:=by change max 0 (min (16*E) _)≤16*E;omega
 have d:(16*E).toNat=4722366482869645213696:=by decide +kernel
 have k:(hv w).lo.toNat < 2^75 :=by have f:=Int.toNat_le_toNat l;rw[d] at f;omega
 change digitH ((hv w).lo.toNat+((hv w).hi.toNat<<<75))=hv w
 have eta (b:Box)(p:0≤b.lo)(q:0≤b.hi): (⟨(b.lo.toNat:ℕ),(b.hi.toNat:ℕ)⟩:Box)=b:=by
    cases b with
    | mk l u => simp_all only [Int.toNat_of_nonneg]
 exact (digit_generic _ _ k).trans (eta _ p q)
def hlookup (a z w:ℕ):Box:=digitH ((z/(2^150)^(w-a))%(2^150))
lemma hlookup_auth (a n z:ℕ)(cc:hcalc a n=(true,z))(w:ℕ)(L:a≤w)(R:w<a+n):
 (ha w).ok=true ∧ hlookup a z w=hv w:=by
 have h:=hextract a n (w-a) (by omega) (by rw [cc])
 rw [show a+(w-a)=w by omega,cc] at h
 exact ⟨h.1,(congrArg digitH h.2).trans (digit_code w)⟩
#print axioms hlookup_auth
end A344388.FineRun
