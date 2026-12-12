import FXCache
set_option maxRecDepth 2048
set_option exponentiation.threshold 3000
namespace A344388.FineRun
open Fixed PackedTaylor
def S176:ℤ:=2^176
def shrink (b:Box)(d:ℤ):Box:=⟨b.lo/d,up b.hi d⟩
def seed176 (a:Args)(k:ℕ):Box:=shrink (pclosed a.m a.g k) (2^944)
def next176 (m p:Box)(k:ℕ):Box:=shrink (mult S176 (shrink m (2^944)) p) (k+1)
def narrowE (b:Box):Box:=clip 0 E (shrink b (2^108))
def segment (a:Args)(k0:ℕ):ℕ→Box
| 0 => seed176 a k0
| d+1 => next176 a.m (segment a k0 d) (k0+d)

def packStep (p:Box)(w:Box):Nat:=
 let b:=narrowE p
 let a:=clip (-E) E (mult E w b)
 b.lo.toNat+(b.hi.toNat <<<72)+((a.lo+E).toNat<<<144)+((a.hi+E).toNat<<<216)
def cacheCol (m w:Box)(k:ℕ)(p:Box):ℕ→ℕ
| 0=>0
| n+1=>packStep p w+((cacheCol m w (k+1) (next176 m p k) n)<<<288)
def colSeed (a:Lit)(k n:ℕ):Nat:=
 let s:=restore a
 cacheCol s.m s.w k (seed176 s k) n
lemma packStep_bound (p w:Box):packStep p w < 2^288:=by
 let v:=narrowE p
 let a:=clip (-E) E (mult E w v)
 have ee: (0:ℤ)≤E:=by decide +kernel
 have vP1:v.lo≤E:=by change max 0 (min E _)≤E;omega
 have vP2:v.hi≤E:=by change max 0 (min E _)≤E;omega
 have vA1:a.lo≤E:=by change max (-E) (min E _)≤E;omega
 have vA2:a.hi≤E:=by change max (-E) (min E _)≤E;omega
 have b1:=Int.toNat_le_toNat vP1
 have b2:=Int.toNat_le_toNat vP2
 have b3:=Int.toNat_le_toNat (show a.lo+E≤2*E by omega)
 have b4:=Int.toNat_le_toNat (show a.hi+E≤2*E by omega)
 change v.lo.toNat+(v.hi.toNat<<<72)+((a.lo+E).toNat<<<144)+((a.hi+E).toNat<<<216)<2^288
 simp only [Nat.shiftLeft_eq]
 have hE:E.toNat=295147905179352825856:=by decide +kernel
 have hE2:(2*E).toNat=590295810358705651712:=by decide +kernel
 rw [hE] at b1 b2;rw [hE2] at b3 b4;omega
def runP (m:Box)(k:ℕ)(p:Box):ℕ→Box
| 0=>p
| d+1=>runP m (k+1) (next176 m p k) d
theorem cachedDigit (m w:Box)(k:ℕ)(p:Box)(t n:ℕ)(ht:t<n):
 (cacheCol m w k p n/(2^288)^t)%(2^288)=packStep (runP m k p t) w:=by
 induction n generalizing k p t with
 | zero=>omega
 | succ n ih=>
   have hc:=packStep_bound p w
   have pp:0< (2^288:ℕ):=by decide +kernel
   cases t with
   | zero=>
     change ((packStep p w + (cacheCol m w (k+1) (next176 m p k) n <<<288)) / (2^288)^0) % (2^288) = packStep p w
     rw [Nat.pow_zero, Nat.div_one, Nat.shiftLeft_eq, Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hc]
   | succ t=>
    rw [Nat.pow_succ,Nat.mul_comm (_^t),←Nat.div_div_eq_div_mul]
    have qq:cacheCol m w k p (n+1)/2^288=cacheCol m w (k+1) (next176 m p k) n:=by
      change (packStep p w + (cacheCol m w (k+1) (next176 m p k) n <<<288)) / 2^288 = _
      rw [Nat.shiftLeft_eq,Nat.add_mul_div_right _ _ pp,Nat.div_eq_of_lt hc,Nat.zero_add]
    rw [qq];exact ih _ _ _ (by omega)
#print axioms cachedDigit
end A344388.FineRun

