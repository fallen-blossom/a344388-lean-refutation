import FXPlace
namespace A344388.FineRun
def dummyCol:Column:=⟨⟨⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0⟩⟩,0,0,0⟩
def packetLookup (a:ℕ)(xs:List Column)(j:ℕ):Column:=(xs[j-a]?).getD dummyCol
def authentic (j:ℕ)(c:Column):Prop:=colSeed (lite j) c.k0 c.count=c.value ∧ correctK j c=true
theorem packet_auth (a:ℕ)(xs:List Column)(hv:valid a xs=true)(hb:boundaries a xs=true)
 (j:ℕ)(L:a≤j)(R:j<a+xs.length):authentic j (packetLookup a xs j):=by
 let t:Fin xs.length:=⟨j-a,by omega⟩
 have h: a+t.val=j:=by dsimp[t];omega
 have eq:packetLookup a xs j=xs[t]:=by simp [packetLookup,t,List.getElem?_eq_getElem (show j-a<xs.length by omega)]
 rw [eq]
 have e1:=valid_get a xs hv t
 have e2:=atBoundary a xs hb t
 rw [h] at e1 e2
 exact ⟨e1,e2⟩
#print axioms packet_auth
end A344388.FineRun
