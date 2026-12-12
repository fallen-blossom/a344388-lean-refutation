import FXCells
namespace A344388.FineRun
open Fixed PackedTaylor
structure Args where
 m : Box
 g : Box
 w : Box
 deriving DecidableEq, Repr
def args (j:ℕ):Args:=
 let x:=X Qscale (sampleIx j 1)
 ⟨meanB x.box,(eGauss Qscale x).box,red (multC Qscale (multC Qscale (wBox Qscale 5056 j 1) (sure (phiB Qscale))) x).box⟩
def clip (L U:ℤ)(b:Box):Box:=⟨max L (min U b.lo),max L (min U b.hi)⟩
structure Compact where
 l : ℤ
 h : ℤ
 z : ℕ
 deriving DecidableEq, Repr
def expand (q:Compact):Box:=⟨q.l*2^q.z,q.h*2^q.z⟩
def squeeze (b:Box):Compact:=
 let z:=(max b.lo.natAbs b.hi.natAbs).log2-92
 ⟨b.lo/(2^z:ℤ),up b.hi (2^z),z⟩
structure Lit where
 m : Compact
 g : Compact
 w : Box
 deriving DecidableEq, Repr
def lite (j:ℕ):Lit:=let a:=args j;⟨squeeze a.m,squeeze a.g,a.w⟩
def restore (q:Lit):Args:=⟨expand q.m,expand q.g,q.w⟩
def cachedC (k:ℕ)(s:Args):Nat:=
 let v:=red (pclosed s.m s.g k)
 let p:=clip 0 E v
 let a:=clip (-E) E (mult E s.w v)
 p.lo.toNat+(p.hi.toNat <<<72)+((a.lo+E).toNat <<<144)+((a.hi+E).toNat <<<216)
def colCache (k a n:ℕ):Nat:=(List.range n).foldr (fun t z=>cachedC k (args (a+t))+(z <<<288)) 0
def colLiteral (k:ℕ)(arr:List Args):Nat:=arr.foldr (fun a z=>cachedC k a+(z <<<288)) 0
def argsList (a n:ℕ):List Args:=(List.range n).map (fun t=>args (a+t))
theorem useLiteral (k a n:ℕ)(arr:List Args)(h:argsList a n=arr):colCache k a n=colLiteral k arr:=by
 subst arr;unfold colCache colLiteral argsList;rw [List.foldr_map]
theorem cachedC_bound (k:ℕ)(s:Args):cachedC k s < 2^288:=by
 let v:=red (pclosed s.m s.g k)
 let p:=clip 0 E v
 let a:=clip (-E) E (mult E s.w v)
 have ee: (0:ℤ)≤E:=by decide +kernel
 have vP1:p.lo≤E:=by change max 0 (min E _)≤E;omega
 have vP2:p.hi≤E:=by change max 0 (min E _)≤E;omega
 have vA1:a.lo≤E:=by change max (-E) (min E _)≤E;omega
 have vA2:a.hi≤E:=by change max (-E) (min E _)≤E;omega
 have b1:=Int.toNat_le_toNat vP1
 have b2:=Int.toNat_le_toNat vP2
 have b3:=Int.toNat_le_toNat (show a.lo+E≤2*E by omega)
 have b4:=Int.toNat_le_toNat (show a.hi+E≤2*E by omega)
 change p.lo.toNat+(p.hi.toNat<<<72)+((a.lo+E).toNat<<<144)+((a.hi+E).toNat<<<216)<2^288
 simp only [Nat.shiftLeft_eq]
 have hE:E.toNat=295147905179352825856:=by decide +kernel
 have hE2:(2*E).toNat=590295810358705651712:=by decide +kernel
 rw [hE] at b1 b2;rw [hE2] at b3 b4
 omega
def litList (a n:ℕ):List Lit:=(List.range n).map (fun t=>lite (a+t))
def lp (k:ℕ)(q:List Lit):ℕ:=q.foldr (fun l z=>cachedC k (restore l)+(z <<<288)) 0
def cp (k a n:ℕ):ℕ:=(List.range n).foldr (fun t z=>cachedC k (restore (lite (a+t))) +(z <<<288)) 0
theorem cp_link (k a n:ℕ)(q:List Lit)(h:litList a n=q):cp k a n=lp k q:=by
 subst q; unfold cp lp litList;rw [List.foldr_map]
#print axioms cp_link
#print axioms cachedC_bound
end A344388.FineRun

