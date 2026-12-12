import Core818
namespace A344388.FineShared
open Fixed PackedTaylor
def nG (j:ℕ):Bool := (eGauss Qscale (X Qscale (sampleIx j 1))).ok
def nH (w:ℕ):Bool :=
 let h:=kC Qscale (X Qscale (sampleIx w 1-370))
 h.ok && decide (0≤(add (exactInt E 4) (red h.box)).lo)
def nR (p:ℕ):Bool:=(kC Qscale (X Qscale (-526+(p:ℤ)))).ok
def flags (f:Nat→Bool)(a n:Nat):Bool:=(List.range n).all (fun t=>f (a+t))
theorem extract (f : ℕ → Bool) (a n k:ℕ)(h:flags f a n=true)(h0:a≤k)(h1:k<a+n):f k=true:=by
 have t:k-a<n:=by omega
 have e:=(List.all_eq_true.mp h) (k-a) (List.mem_range.mpr t)
 change f (a+(k-a))=true at e
 rwa [show a+(k-a)=k by omega] at e
end A344388.FineShared
