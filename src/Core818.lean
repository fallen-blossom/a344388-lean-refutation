import Mathlib.Data.Nat.Factorial.Basic
namespace A344388.High
def coeffs : List ℤ := [3635410559798733,-282833330806564,-167543412442011,-72288829778350,-18925211664751,9829739542600,7879530184060,1659949088061,-1348413499549,-1321520227944,-391429108873,200853298927,283709618011,128782815275,-15699059792,-64680370667,-44805320969,-8702521822,12425354877,14477568414,6890859521,-622203938,-3805983158,-3168404415,-1096151716,527498999,1036718266,738247222,187749583,-185653370,-284908167,-187739416,-35072912,43794435,108080656,48897420]
end A344388.High
namespace A344388.Fixed
open A344388.High
structure Box where
 lo:ℤ
 hi:ℤ
 deriving Repr, DecidableEq
def exactInt (S n:ℤ) : Box := ⟨S*n,S*n⟩
def up (a d:ℤ) := -((-a)/d)
def rat (S a b:ℤ) : Box := ⟨S*a/b,up (S*a) b⟩
def add (a b:Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩
def neg (a:Box) : Box := ⟨-a.hi,-a.lo⟩
def sub (a b:Box) := add a (neg b)
def mult (S:ℤ) (a b:Box) : Box :=
  let ll:=a.lo*b.lo; let lh:=a.lo*b.hi;let hl:=a.hi*b.lo;let hh:=a.hi*b.hi
  ⟨min (min ll lh) (min hl hh) / S, up (max (max ll lh) (max hl hh)) S⟩
def invPos (S:ℤ) (a:Box) : Box := ⟨S^2/a.hi,up (S^2) a.lo⟩
def divPos (S:ℤ) (a b:Box) := mult S a (invPos S b)
def widen (a:Box) (e:ℤ) : Box := ⟨a.lo-e,a.hi+e⟩
def horner (S:ℤ) (b:Box) (c:ℕ→Box) : ℕ→ℕ→Box
 | 0,_ => exactInt S 0
 | n+1,j => add (c j) (mult S b (horner S b c n (j+1)))
def expCore (S:ℤ) (b:Box) : Box := horner S b (fun j=>rat S 1 j.factorial) 18 0
def oddCore (S:ℤ) (b:Box) (negTerm:Bool) (n:ℕ) :=
  let v:=mult S b b;let q:=if negTerm then neg v else v
  mult S b (horner S q (fun j=>rat S 1 (2*(j:ℤ)+1)) n 0)
def withError (S:ℤ) (b:Box) (n d:ℤ) : Box:=widen b (up (S*n) d)
def eb (S:ℤ) (a:Box) := withError S (expCore S a) 1 (10^22)
def ab (S:ℤ) (a:Box) := withError S (oddCore S a true 16) 1 (10^17)
def bConst (S a:ℤ):Box:= withError S (rat S a (10^20)) 1 (10^20)
def logTwo (S:ℤ):Box := bConst S 69314718055994530942
def piB (S:ℤ):Box := bConst S 314159265358979323846
def atanHalf (S:ℤ):Box := bConst S 46364760900080611621
def phiB (S:ℤ):Box := bConst S 39894228040143267794
def pow2B (S:ℤ) : ℤ→Box
  | .ofNat k => exactInt S ((2:ℤ)^k)
  | .negSucc k => rat S 1 ((2:ℤ)^(k+1))
def memberRat (S:ℤ) (q:Box) (l h d:ℤ) :Bool := decide (l*S≤q.lo*d ∧ q.hi*d≤h*S)
def within (S:ℤ) (b:Box) (n d:ℤ):Bool := decide (-n*S ≤ b.lo*d ∧ b.hi*d ≤n*S)
def eReduced (S:ℤ) (b:Box) (k:ℤ) := sub b (mult S (exactInt S k) (logTwo S))
def eRange (S:ℤ) (b:Box) (k:ℤ) := mult S (pow2B S k) (eb S (eReduced S b k))
def Qscale:ℤ := 2^1120
def gridUnit (S:ℤ) (sgn:Bool) :Box:=withError S (expCore S (rat S (if sgn then -1 else 1) 128)) 1 (10^48)
def powGrid (S:ℤ) (b:Box) (n:ℕ):Box:=
  if z:n=0 then exactInt S 1 else
    let u:=powGrid S b (n/2)
    let q:=mult S u u
    if n%2=0 then q else mult S q b
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.zero_lt_of_ne_zero z) (by decide)
def expGrid (S:ℤ):ℤ→Box
 | .ofNat n => powGrid S (gridUnit S false) n
 | .negSucc n => powGrid S (gridUnit S true) (n+1)
def two (S:ℤ):Box:=exactInt S 2
def half (S:ℤ):Box:=rat S 1 2
def one (S:ℤ):Box:=exactInt S 1
def invArg (S:ℤ) (b:Box) (flip:Bool):Box:= if flip then invPos S b else b
def reduceA (S:ℤ) (u:Box) (shift:Bool):Box:= if shift then
    divPos S (sub u (half S)) (add (one S) (mult S u (half S))) else u
def fullA (S:ℤ) (b:Box) (flip shift:Bool) :Box :=
  let u:=invArg S b flip;let r:=ab S (reduceA S u shift)
  let a:=if shift then add (atanHalf S) r else r
  if flip then sub (mult S (half S) (piB S)) a else a
def logM (S:ℤ) (b:Box) (k:ℤ):Box := mult S b (pow2B S (-k))
def logR (S:ℤ) (m:Box):Box:=divPos S (sub m (one S)) (add m (one S))
def fullL (S:ℤ) (b:Box) (k:ℤ):Box:=
  let rr:=logR S (logM S b k)
  add (mult S (exactInt S k) (logTwo S)) (withError S (mult S (two S) (oddCore S rr false 14)) 1 (10^20))
structure Checked where
  box:Box
  ok:Bool
def sure (b:Box):Checked:=⟨b,true⟩
def addC (a b:Checked):Checked:=⟨add a.box b.box,a.ok && b.ok⟩
def negC (a:Checked):Checked:=⟨neg a.box,a.ok⟩
def subC (a b:Checked):Checked:=addC a (negC b)
def multC (S:ℤ) (a b:Checked):Checked:=⟨mult S a.box b.box,a.ok && b.ok⟩
def divC (S:ℤ) (a b:Checked):Checked:=⟨divPos S a.box b.box,a.ok && b.ok && decide (0<b.box.lo)⟩
def eWitness (S:ℤ) (a:Box):ℤ := ((a.lo+a.hi)*10^20+69314718055994530942*S)/(2*69314718055994530942*S)
def expC (S:ℤ) (a:Checked):Checked:=
  let k:=eWitness S a.box
  ⟨eRange S a.box k,a.ok && within S (eReduced S a.box k) 7 20⟩
def lWitness (S:ℤ) (a:Box):ℤ:=
  let m:=(a.lo+a.hi)/2
  let t:ℤ:=(m.natAbs.log2:ℤ)-(S.natAbs.log2:ℤ)
  if 2*m > 3*(pow2B S t).hi then t+1 else t
def lnC (S:ℤ) (a:Checked):Checked:=
  let b:=a.box;let k:=lWitness S b;let m:=logM S b k
  ⟨fullL S b k,a.ok && decide (0<b.lo) && decide (0<(add m (one S)).lo) &&
    within S (logR S m) 201 1000⟩
def atanC (S:ℤ) (a:Checked):Checked:=
  let b:=a.box;let fl:=decide (S<b.lo);let u:=invArg S b fl
  let sh:=decide (S<4*u.hi)
  ⟨fullA S b fl sh,a.ok && decide (0≤b.lo) && (!fl || decide (0<b.lo)) &&
    (!sh || decide (0<(add (one S) (mult S u (half S))).lo)) &&
    within S (reduceA S u sh) 167 500⟩
def clBox (S:ℤ) (z:Checked):List ℤ→Checked×Checked
 | []=> (sure (exactInt S 0),sure (exactInt S 0))
 | k::ks=> let (a,b):=clBox S z ks
           (subC (addC (sure (rat S k (10^16))) (multC S (multC S (sure (two S)) z) a)) b,a)
def hrC (S:ℤ) (t:Checked):Checked:=
  let w:=subC (divC S (multC S (sure (exactInt S 4)) t) (sure (piB S))) (sure (one S))
  let (a,b):=clBox S w coeffs
  subC (multC S w a) b
def absBox (b:Box):Box := if b.hi≤0 then neg b else if 0≤b.lo then b else ⟨0,max (-b.lo) b.hi⟩
def absC (a:Checked):Checked:=⟨absBox a.box,a.ok⟩
def lgC (S:ℤ) (a:Checked):Checked:=multC S (lnC S (addC (sure (one S)) (multC S a a))) (sure (half S))
def kC (S:ℤ) (a:Checked):Checked:=addC (lgC S a) (hrC S (atanC S (absC a)))
def X (S j:ℤ):Checked:=sure (expGrid S j)
def eGauss (S:ℤ) (a:Checked):Checked:=expC S (negC (multC S (multC S a a) (sure (half S))))
def weightC (S j:ℤ):Checked:=multC S (multC S (sure (phiB S)) (X S j)) (eGauss S (X S j))
def highC (S i j:ℤ):Checked:=
  let z:=X S (i+j)
  multC S (weightC S j) (addC (kC S (subC (sure (one S)) z)) (kC S (addC (sure (one S)) z)))
def lowC (S i j:ℤ):Checked:=
  let z:=X S (i+j);let m:=X S (j-i)
  multC S (multC S (multC S (weightC S j) (eGauss S (X S i))) (addC (expC S z) (expC S (negC z))))
    (addC (sure (rat S i 128)) (kC S m))
def inRatB (a:Checked) (l h d:ℤ):Bool:=a.ok && memberRat Qscale a.box l h d
end A344388.Fixed

namespace A344388.Cert
noncomputable section
def D : Int := 2122022878497528469090467840000000
def nums : Array Int := #[377325458321465260116139, -11753397872729222903893173, 177719096461816025167087430, -1738652475662746828986531642, 12378438777064461107086502121, -68413708890691476207007714935, 305889740203372522144682022300, -1139288867368761608546181693540, 3616067066501769524624591383395, -9976050892568467822590669214845, 24404960069179244597357954045850, -54282067199302046136872067082470, 114426263477456584098370260902985, -252962473553507584114458316976535, 1236675746987735365838865051046920, 1236675746987735365838865051046920, -252962473553507584114458316976535, 114426263477456584098370260902985, -54282067199302046136872067082470, 24404960069179244597357954045850, -9976050892568467822590669214845, 3616067066501769524624591383395, -1139288867368761608546181693540, 305889740203372522144682022300, -68413708890691476207007714935, 12378438777064461107086502121, -1738652475662746828986531642, 177719096461816025167087430, -11753397872729222903893173, 377325458321465260116139]
end
end A344388.Cert

namespace A344388.Tabulate
def mixed (N W:ℕ) (nums:ℕ→ℤ) (j:ℕ):ℤ:=((List.range W).map (fun k=>if k≤j ∧ j-k<N then nums k else 0)).sum
end A344388.Tabulate
namespace A344388.Fixed
open A344388.Tabulate
def sumBoxes (f:ℕ→Checked) :ℕ→Checked
 | 0=>sure ⟨0,0⟩
 | n+1=>addC (sumBoxes f n) (f n)
def wInt (N j:ℕ) :ℤ:=mixed N 30 (fun k=>A344388.Cert.nums[k]!) j
def wBox (S:ℤ) (N j:ℕ) (d:ℤ):Checked:=
  sure (rat S (d*wInt N j) (128*A344388.Cert.D))
def sampleIx (j:ℕ) (d:ℤ):ℤ := -4608+(j-14:ℤ)*d
def rawRule (S i:ℤ) (N:ℕ) (d:ℤ) (high:Bool) (start len:ℕ):Checked:=
  sumBoxes (fun k=>let j:=start+k;let v:=sampleIx j d
    multC S (wBox S N j d) (if high then highC S i v else lowC S i v)) len

def dataChunk (a:Checked) (den:ℤ) : ℤ×ℤ×Bool :=
  ((a.box.lo*den)/Qscale,up (a.box.hi*den) Qscale,a.ok)
def testLow (stride:ℕ): List (ℕ×ℕ×(ℤ×ℤ×Bool)) :=
 (List.range ((1293+stride-1)/stride)).map (fun z=>
   let s:=z*stride;let l:=min stride (1293-s)
   (s,l,dataChunk (rawRule Qscale (-768) 1264 4 false s l) (10^17)))
end A344388.Fixed
namespace A344388.PackedTaylor
open A344388.Fixed
instance : Inhabited Box:=⟨⟨0,0⟩⟩
def E:ℤ:=2^68
def red (a:Box):Box:=⟨a.lo/2^1052,up a.hi (2^1052)⟩
def pw (a:Box) :ℕ→Box
| 0 =>exactInt E 1
| n+1 =>mult E a (pw a n)
def idx (i0:ℤ) (i:ℕ):ℤ:=i0+4*(i:ℤ)
def v (j:ℕ):ℤ:=sampleIx j 4
def Adata (j:ℕ):Box×Box×Bool:=
 let a:=multC Qscale (wBox Qscale 1264 j 4) (weightC Qscale (v j))
 (red a.box,red (X Qscale (v j-504)).box,a.ok)
def Hdata (i0:ℤ) (m w:ℕ):Box×Bool:=
 let k:=kC Qscale (X Qscale (v w-idx i0 (m-1)))
 (add (exactInt E 4) (red k.box),k.ok)
def Rdata (i:ℤ):Box×Box×Box×Bool:=
 let g:=eGauss Qscale (X Qscale i)
 let k:=kC Qscale (X Qscale i)
 (red g.box,red k.box,red (X Qscale (i+504)).box,g.ok && k.ok)
structure Entries where
 a:Array (Box×Box×Bool)
 h:Array (Box×Bool)
 r:Array (Box×Box×Box×Bool)
 deriving DecidableEq
def make (i0:ℤ) (n m:ℕ):Entries:=
 ⟨Array.ofFn (fun j:Fin n=>Adata j), Array.ofFn (fun w:Fin (n+m-1)=>Hdata i0 m w),
  Array.ofFn (fun p:Fin m=>Rdata (idx i0 p))⟩
def dg:Nat:=168
def pkN (xs:Array Nat) :Nat:=xs.foldr (fun x p=>x+(p <<< dg)) 0
def sums (xs:Array Nat):Nat:=xs.foldl (·+·) 0
def getd (P j:Nat):Nat:=(P >>> (dg*j)) % 2^dg
structure Conv where
 nums:Array Box
 mass:Box
 ok:Bool
def cvs (a:Array Box) (h:Array (Box×Bool)) (m:Nat):Conv:=Id.run do
 let pp:=a.map (fun b=>b.lo.toNat);let ph:=a.map (fun b=>b.hi.toNat)
 let ml:=a.map (fun b=>(-b.hi).toNat);let mh:=a.map (fun b=>(-b.lo).toNat)
 let hl:=(h.map (fun b=>b.1.lo.toNat)).reverse
 let hh:=(h.map (fun b=>b.1.hi.toNat)).reverse
 let pl:=pkN pp * pkN hl;let pu:=pkN ph * pkN hh
 let nl:=pkN ml * pkN hl;let nu:=pkN mh * pkN hh
 let xs:=Array.ofFn (fun p:Fin m=>
   let k:=a.size-1+p.val
   let l:ℤ:=(getd pl k:ℤ)-(getd nu k:ℤ);let u:ℤ:=(getd pu k:ℤ)-(getd nl k:ℤ)
   (⟨l/E,up u E⟩: Box))
 let b:=h.all (fun y=>y.2 && decide (0≤y.1.lo ∧ y.1.lo≤y.1.hi)) &&
    a.all (fun x=>decide (x.lo≤x.hi)) &&
    decide ((max (sums ph) (sums mh))*(sums hh)<2^dg)
 return ⟨xs,⟨(sums pp:ℤ)-(sums mh:ℤ),(sums ph:ℤ)-(sums ml:ℤ)⟩,b⟩
def evalRows (i0:ℤ) (m depth:ℕ) (t:Entries) (removeBase:Bool:=true):Array Box×Bool:=Id.run do
 let mut acc:=Array.replicate m (exactInt E 0)
 let mut ok:=t.a.all (fun z=>z.2.2) && t.r.all (fun z=>z.2.2.2)
 for k in [:depth] do
   let a:=t.a.map (fun z=>mult E z.1 (pw z.2.1 (2*k)))
   let c:=cvs a t.h m
   ok:=ok && c.ok
   for p in [:m] do
     let i:=idx i0 p;let (g,_,z,_) :=t.r[p]!
     let zz:=add c.nums[p]! (mult E (rat E (i-512) 128) c.mass)
     let coef:=mult E (rat E 2 (2*k).factorial) (pw z (2*k))
     acc:=acc.modify p (fun old=>add old (mult E g (mult E coef zz)))
 for p in [:m] do
   let (_,base,_,_):=t.r[p]!
   if removeBase then acc:=acc.modify p (fun old=>sub (sub old base) (rat E 5588262330844 (10^14)))
 return (acc,ok)
def as17 (a:Box):ℤ×ℤ:=((a.lo*10^17)/E,up (a.hi*10^17) E)
def demo (i0:ℤ) (m:Nat):Array (ℤ×ℤ)×Bool:=
 let z:=evalRows i0 m 7 (make i0 1293 m)
 (z.1.map as17,z.2)
def makeAt (i0:ℤ) (start n m:Nat):Entries:=
 ⟨Array.ofFn (fun j:Fin n=>Adata (start+j)),Array.ofFn (fun w:Fin (n+m-1)=>Hdata i0 m (start+w)),
 Array.ofFn (fun p:Fin m=>Rdata (idx i0 p))⟩
def part (start n:Nat):Array (ℤ×ℤ)×Bool:=
 let z:=evalRows (-768) 4 7 (makeAt (-768) start n 4) false
 (z.1.map as17,z.2)
end A344388.PackedTaylor

namespace A344388.Shared
structure I where
 l:Int
 h:Int
 deriving DecidableEq, Repr
def E:Int := 2^68
def up (a d:Int):Int:= -((-a)/d)
def rat (a d:Int):I:=⟨E*a/d,up (E*a) d⟩
def add (x y:I):I:=⟨x.l+y.l,x.h+y.h⟩
def sub (x y:I):I:=⟨x.l-y.h,x.h-y.l⟩
def mult (x y:I):I:=
 let ll:=x.l*y.l; let lh:=x.l*y.h; let hl:=x.h*y.l;let hh:=x.h*y.h
 ⟨(min (min ll lh) (min hl hh))/E,up (max (max ll lh) (max hl hh)) E⟩
def power (a:I):Nat→I
 | 0 =>⟨E,E⟩
 | n+1 =>mult a (power a n)
def fact : Nat→Nat
 | 0 =>1
 | n+1 =>(n+1)*fact n
structure Chan where
 pl:Nat
 ph:Nat
 ml:Nat
 mh:Nat
 lo:Int
 hi:Int
structure Row where
 g:I
 base:I
 z:I
def dig (p i:Nat):Int:=((p>>>(168*i))%(2^168):Nat)
def one (c:Chan)(r:Row)(i:Int)(p k:Nat):I:=
 let co:=mult (rat 2 (fact (2*k))) (power r.z (2*k))
 let zw:I:=⟨(dig c.pl p-dig c.mh p)/E,up (dig c.ph p-dig c.ml p) E⟩
 add ⟨0,0⟩ (mult r.g (mult co (add zw (mult (rat (i-512) 128) ⟨c.lo,c.hi⟩))))
def out (cs:List Chan)(r:Row)(i:Int)(p:Nat):I:=
 let one':=fun k:Nat=>if h:k<cs.length then one cs[k] r i p k else ⟨0,0⟩
 let b:=(List.range 7).foldl (fun acc k => add acc (one' k)) ⟨0,0⟩
 sub (sub b r.base) (rat 5588262330844 (10^14))
def okRow (cs:List Chan)(r:Row)(i:Int)(p:Nat):Bool:=
 let a:=out cs r i p
 decide ((-500200000:Int)*E≤a.l*10^17 ∧ a.h*10^17≤500200000*E)
def batchPass (cs:List Chan)(rs:List Row)(i:Int):Bool:=
 (List.range rs.length).all (fun p=>if h:p<rs.length then okRow cs rs[p] (i+4*(p:Int)) p else false)

end A344388.Shared
namespace A344388.PackingLeaf
structure I where
 l:Int
 h:Int
def E:Int:=2^68
def up (a d:Int):Int:= -((-a)/d)
def mult (x y:I):I:=
 let ll:=x.l*y.l; let lh:=x.l*y.h; let hl:=x.h*y.l;let hh:=x.h*y.h
 ⟨(min (min ll lh) (min hl hh))/E,up (max (max ll lh) (max hl hh)) E⟩
def pw (a:I):Nat→I
 | 0 =>⟨E,E⟩
 | n+1 =>mult a (pw a n)
def packSum (xs:List Nat):Nat×Nat:=
 xs.foldr (fun u z=>(u+(z.1<<<168),u+z.2)) (0,0)
def leafA (ds:List (I×I)) (k:Nat):List (Nat×Nat):=
 let a:=ds.map (fun z=>mult z.1 (pw z.2 (2*k)))
 [packSum (a.map (fun v=>v.l.toNat)),packSum (a.map (fun v=>v.h.toNat)),
  packSum (a.map (fun v=>(-v.h).toNat)),packSum (a.map (fun v=>(-v.l).toNat))]
def leafH (ds:List I):List (Nat×Nat):=
 [packSum (ds.map (fun v=>v.l.toNat)),packSum (ds.map (fun v=>v.h.toNat))]
def stack (vl:List Nat)(width:Nat):Nat:=vl.foldr (fun v p=> v+(p <<< width)) 0


end A344388.PackingLeaf
namespace A344388.Shared
def toBox (x:I):A344388.Fixed.Box:=⟨x.l,x.h⟩
def pieces (v:Nat):List Nat→Bool
 | []=>true
 | u::us=> v%(2^5376)==u && pieces (v>>>5376) us
end A344388.Shared

