import FGFlags
namespace A344388.FineRun
open Fixed PackedTaylor
def cellP (k j:ℕ):Box:=
 let x:=X Qscale (sampleIx j 1);red (pclosed (meanB x.box) (eGauss Qscale x).box k)
def cellA (k j:ℕ):Box:=
 let x:=X Qscale (sampleIx j 1)
 let w:=multC Qscale (multC Qscale (wBox Qscale 5056 j 1) (sure (phiB Qscale))) x
 let b:=mult E (red w.box) (cellP k j)
 ⟨max (-E) (min E b.lo),max (-E) (min E b.hi)⟩
def coded (k j:ℕ):ℕ:=
 let a:=cellA k j;let p:=cellP k j
 p.lo.toNat + (p.hi.toNat <<< 72)+ ((a.lo+E).toNat <<< 144)+((a.hi+E).toNat <<< 216)
def packCells (k a n:ℕ):ℕ:=(List.range n).foldr (fun t z=>coded k (a+t)+(z <<< 288)) 0
end A344388.FineRun
