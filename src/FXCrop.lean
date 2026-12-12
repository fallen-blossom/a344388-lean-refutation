import FXRowCut
set_option maxRecDepth 16000
namespace A344388.FineRun
open Fixed PackedTaylor FinalFine
def rowLo (k:ℕ):ℕ:=li k-4096
def rowHi (k:ℕ):ℕ:=min 897 (ri k+1-4096)
lemma rowLimits (k p:ℕ)(hp:p<897)(h:hit k (p+4096)):rowLo k≤p ∧ p<rowHi k:=by
 change li k≤p+4096 ∧ p+4096≤ri k at h;unfold rowLo rowHi;omega
def crop (z k:ℕ):ℕ:=(z / D^(5084+rowLo k)) % D^(rowHi k-rowLo k)
def cropD (v k p:ℕ):ℕ:=(v/D^(p-rowLo k))%D
theorem crop_digit (k p z:ℕ)(h1:rowLo k≤p)(h2:p<rowHi k):cropD (crop z k) k p=get200 z p:=by
 let a:=rowLo k
 let n:=rowHi k-a
 let i:=p-a
 have ai:a+i=p:=by dsimp [a,i];omega
 have hi:i<n:=by dsimp[a,i,n];omega
 let w:=z/D^(5084+a)
 have splitN:D^(n-i)*D^i=D^n:=Nat.pow_sub_mul_pow _ (by omega)
 have dt:D∣ D^(n-i):=dvd_pow_self _ (by omega)
 change ((w % (D^n))/D^i)%D=get200 z p
 rw [←splitN,Nat.mod_mul_left_div_self, Nat.mod_mod_of_dvd _ dt]
 unfold w get200
 rw [Nat.shiftRight_eq_div_pow,Nat.pow_mul, Nat.div_div_eq_div_mul, ←pow_add]
 rw [show 5084+a+i=5084+p by omega]
 rfl
structure CutValues where
 zll:ℕ
 zhh:ℕ
 zbl:ℕ
 zbh:ℕ
 mass:Box
 deriving DecidableEq
def sliceC (k:ℕ)(b:Convs):CutValues:=⟨crop b.pll k,crop b.uhh k,crop b.bll k,crop b.bhh k,b.mass⟩
def slicedZ (k p:ℕ)(b:CutValues):Box:=⟨((cropD b.zll k p:ℤ)-cropD b.zbh k p)/E,
 up ((cropD b.zhh k p:ℤ)-cropD b.zbl k p) E⟩
theorem sliceZeq (k p:ℕ)(b:Convs)(hp:p<897)(h:hit k (p+4096)):slicedZ k p (sliceC k b)=evalZ b p:=by
 obtain ⟨hl,hu⟩:=rowLimits k p hp h
 simp only [slicedZ,sliceC,crop_digit k p _ hl hu,evalZ]
def vectorPick (c:ℕ→Column)(v:ℕ→CutValues)(p k:ℕ):Box:=
 if hit k (p+4096) then mult E (evalC c k p) (add (slicedZ k p (v k)) (mult E (rat E (iFine p-512) 128) (v k).mass)) else zbox
theorem vecPick (c:ℕ→Column)(v:ℕ→CutValues)(p k H0 H1:ℕ)(hp:p<897)
 (h:v k=sliceC k (assess c k H0 H1)):vectorPick c v p k=pick c p k H0 H1:=by
 unfold vectorPick pick;split
 · rename_i z;rw[h,sliceZeq k p _ hp z];rfl
 · rfl
def vacc (c:ℕ→Column)(h:ℕ→Box)(v:ℕ→CutValues)(p:ℕ):Box:=
 sub (addN (fun k=>vectorPick c v p k) 335) (sub (hm h (p+4466)) (exactInt E 4))
theorem addNcongr (f g:ℕ→Box)(n:ℕ)(z:∀k,k<n→f k=g k):addN f n=addN g n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw [addN,addN,z _ (by omega),ih (fun k hk=>z k (by omega))]
theorem acc_eq (c:ℕ→Column)(h:ℕ→Box)(v:ℕ→CutValues)(p:ℕ)(hp:p<897)
 (ok:∀k,k<335→v k=sliceC k (assess c k (pkh h 0) (pkh h 1))):
 vacc c h v p=acc c h p:=by
   exact congrArg (fun w=>sub w (sub (hm h (p+4466)) (exactInt E 4)))
    (addNcongr _ _ 335 (fun k hk=>vecPick _ _ _ _ _ _ hp (ok k hk)))
#print axioms crop_digit
#print axioms acc_eq
end A344388.FineRun
