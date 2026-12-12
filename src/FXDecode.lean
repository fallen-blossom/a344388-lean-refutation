import FXColSem
import FXProd
namespace A344388.FineRun
open Fixed PackedTaylor Real High Poisson
def B72:Nat:=2^72
def lane (z i:ℕ):ℕ:=(z/B72^i)%B72
def decodedP (z:ℕ):Box:=⟨(lane z 0:ℤ),(lane z 1:ℤ)⟩
def decodedA (z:ℕ):Box:=⟨(lane z 2:ℤ)-E,(lane z 3:ℤ)-E⟩
lemma splitDigits (a b c d:ℕ)(ha:a<B72)(hb:b<B72)(hc:c<B72)(hd:d<B72):
 let z:=a+(b<<<72)+(c<<<144)+(d<<<216)
 lane z 0=a ∧ lane z 1=b ∧ lane z 2=c ∧ lane z 3=d:=by
 have P:0<B72:=by decide +kernel
 have e72:(2^72:ℕ)=B72:=rfl
 have e144:(2^144:ℕ)=B72*B72:=by decide +kernel
 have e216:(2^216:ℕ)=B72*(B72*B72):=by decide +kernel
 have elt(x y:ℕ)(h:x<B72):(x+y*B72)/B72=y:=by rw[Nat.add_mul_div_right _ _ P,Nat.div_eq_of_lt h,Nat.zero_add]
 have modl(x y:ℕ)(h:x<B72):(x+y*B72)%B72=x:=by rw[Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h]
 have q:a+b*B72+c*(B72*B72)+d*(B72*(B72*B72))=a+(b+(c+d*B72)*B72)*B72:=by ring
 dsimp only; simp only [lane,Nat.shiftLeft_eq,e72,e144,e216,q]
 simp only [pow_succ,pow_zero,one_mul,Nat.div_one,←Nat.div_div_eq_div_mul]
 simp only [elt _ _ ha,elt _ _ hb,elt _ _ hc,modl _ _ ha,modl _ _ hb,modl _ _ hc,Nat.mod_eq_of_lt hd]
 trivial
lemma read_step (p w:Box):
 decodedP (packStep p w)=narrowE p ∧ decodedA (packStep p w)=clip (-E) E (mult E w (narrowE p)):=by
 let b:=narrowE p;let a:=clip (-E) E (mult E w b)
 have ee:0≤E:=epos.le
 have bd:0≤b.lo ∧ b.lo≤E ∧ 0≤b.hi ∧ b.hi≤E:=by
    change 0≤max 0 _ ∧ max 0 (min E _)≤E ∧ 0≤max 0 _ ∧ max 0 (min E _)≤E;omega
 have ad: -E≤a.lo ∧ a.lo≤E ∧ -E≤a.hi ∧ a.hi≤E:=by
    change -E≤max (-E) _ ∧ max (-E) (min E _)≤E ∧ -E≤max (-E) _ ∧ max (-E) (min E _)≤E;omega
 have cut:((B72:ℕ):ℤ)=4722366482869645213696:=by decide +kernel
 have ab:E=295147905179352825856:=by decide +kernel
 have h:=splitDigits b.lo.toNat b.hi.toNat (a.lo+E).toNat (a.hi+E).toNat (by omega) (by omega) (by omega) (by omega)
 change lane (packStep p w) 0=_ ∧ lane (packStep p w) 1=_ ∧ lane (packStep p w) 2=_ ∧ lane (packStep p w) 3=_ at h
 rcases h with ⟨h0,h1,h2,h3⟩
 change decodedP (packStep p w)=b ∧ decodedA (packStep p w)=a
 simp only [decodedP,decodedA,h0,h1,h2,h3,Int.toNat_of_nonneg bd.1,Int.toNat_of_nonneg bd.2.2.1,
    Int.toNat_of_nonneg (show 0≤a.lo+E by omega),Int.toNat_of_nonneg (show 0≤a.hi+E by omega),add_sub_cancel_right]
 simp
#print axioms read_step
end A344388.FineRun
namespace A344388.FineRun
open Fixed PackedTaylor Real Poisson High
noncomputable def weightsActual (j:ℕ):ℝ:=fineW j*normG*exp (fineV j)
theorem weightInteger (j:ℕ):encl E (restore (lite j)).w (weightsActual j):=by
 have wr:cert Qscale (wBox Qscale 5056 j 1) (fineW j):=by
    apply sure_sound
    convert rat_encl Qscale (1*(wInt 5056 j):ℤ) (128*A344388.Cert.D) (by decide +kernel) using 1
    push_cast; rw [one_mul];rfl
 exact red_sound (multC_sound Qscale_pos (multC_sound Qscale_pos wr (sure_sound (phiB_sound Qscale_pos))) (xok Qscale_pos (vi j)) rfl)
def selected (d:Column)(k:ℕ):Nat:=(d.value/(2^288)^(k-d.k0))%(2^288)
theorem decodeColumn (j k:ℕ)(hj:j<5085)(hk:k<335)(g:gaussOK (vi j))
 (c:Column)(hC:colSeed (lite j) c.k0 c.count=c.value)(hl:c.k0≤k)(ht:k<c.k0+c.count):
 encl E (decodedP (selected c k)) (prob (exp (fineV j)) k) ∧
 encl E (decodedA (selected c k)) (basisA j k):=by
 have hkn:c.k0+(k-c.k0)=k:=by omega
 obtain ⟨p,hp,hr⟩:=unpackColReal j c.k0 c.count (k-c.k0) g (by omega)
 rw [hkn] at hr
 have sd:selected c k=packStep p (restore (lite j)).w:=by
   unfold selected;rw [←hC];exact hp
 have pair:=read_step p (restore (lite j)).w
 rw [sd,pair.1,pair.2]
 refine ⟨hr,?_⟩
 have a0:=mult_encl epos (weightInteger j) hr
 have ab:=abs_le.mp (SafePack.basisA_abs hj k)
 have e:0≤(E:ℝ):=by exact_mod_cast epos.le
 have bot: ((-E:ℤ):ℝ)≤(E:ℝ)*basisA j k:=by
   have z:=mul_le_mul_of_nonneg_left ab.1 e;push_cast;linarith
 have top: (E:ℝ)*basisA j k≤(E:ℝ):=by
   simpa using mul_le_mul_of_nonneg_left ab.2 e
 exact SafePack.clamp_sound a0 bot top
#print axioms decodeColumn
end A344388.FineRun
