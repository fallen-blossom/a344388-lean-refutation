import Core818
namespace A344388.EndToEnd
open A344388.PackedTaylor A344388.Fixed
abbrev LI := A344388.PackingLeaf.I
def leafBox (a:LI):Box:=⟨a.l,a.h⟩
def recA (x: LI×LI):Box×Box×Bool:=(leafBox x.1,leafBox x.2,true)
def recH (x:LI):Box×Bool:=(leafBox x,true)
def recR (x:Shared.Row):Box×Box×Box×Bool:=(Shared.toBox x.g,Shared.toBox x.base,Shared.toBox x.z,true)
def iH (t:ℕ):=Hdata (-4024) 818 (2109-t)
def iR (p:ℕ):=Rdata (idx (-4024) p)
def Matches (f:ℕ→β)(e:α→β)(s n:ℕ)(ds:List (List α)):Prop:=
 (List.range' s n).map f=ds.flatten.map e
lemma matches_nil (f:ℕ→β)(e:α→β)(s:ℕ):Matches f e s 0 []:=rfl
lemma matches_cons {f:ℕ→β}{e:α→β}{s n m:ℕ}{x:List α}{xs:List (List α)}
 (first:(List.range' s n).map f=x.map e) (rest:Matches f e (s+n) m xs):
 Matches f e s (n+m) (x::xs):=by
 unfold Matches at *
 rw [←List.range'_append_1,List.map_append,first,rest,List.flatten_cons,List.map_append]
lemma matches_len {f:ℕ→β}{e:α→β}{n:ℕ}{ds:List (List α)}(h:Matches f e 0 n ds):ds.flatten.length=n:=by
 have a:=congrArg List.length h
 simpa only [List.length_map,List.length_range'] using a.symm
lemma matches_at {f:ℕ→β}{e:α→β}{n:ℕ}{ds:List (List α)}(h:Matches f e 0 n ds)(j:ℕ)(hj:j<n):
 f j=e (ds.flatten[j]'(by rw [matches_len h];exact hj)):=by
 unfold Matches at h
 rw [←List.range_eq_range'] at h
 have h1:j<((List.range n).map f).length:=by simpa using hj
 have g:=List.getElem_of_eq h h1
 simpa only [List.getElem_map,List.getElem_range] using g
end A344388.EndToEnd
