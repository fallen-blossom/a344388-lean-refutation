import EData
namespace A344388.EndToEnd
def la (x:List (LI×LI))(k j:Nat):Nat×Nat:=(PackingLeaf.leafA x k)[j]!
def lh (x:List LI)(j:Nat):Nat×Nat:=(PackingLeaf.leafH x)[j]!
def fuse (v:List (Nat×Nat)):Nat×Nat:=(PackingLeaf.stack (v.map Prod.fst) 5376,(v.map Prod.snd).sum)
end A344388.EndToEnd
