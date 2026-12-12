import PacksLite
import Col818
namespace A344388.EndToEnd
open PackedTaylor Fixed
theorem glueA {xs:List (List (LI×LI))} {k n:Nat} {d:Direction}{a ma:Nat}
 (hd:di d=n) (h:fuse (xs.map (fun q=>la q k n))=(a,ma)):
 assemble (xs.map (fun q=>astat q k d))=(a,ma):=by
  subst n;exact h
theorem glueH {xs:List (List LI)} {n:Nat} {d:Direction}{a ma:Nat}
 (hd:hi d=n) (h:fuse (xs.map (fun q=>lh q n))=(a,ma)):
 assemble (xs.map (fun q=>hstat q d))=(a,ma):=by
  subst n;exact h
theorem finishA (xs k d a ma) (hw:goodWidth xs) (hx:Matches Adata recA 0 1293 xs)
 (u:assemble (xs.map (fun q=>astat q k d))=(a,ma)):
 pkN (XA xs k d).toArray=a ∧ (∑j∈Finset.range 1293,actualA d k j)=ma:=by
  have z:=(assemble_A xs k d hw).symm.trans u
  exact ⟨congrArg Prod.fst z,(XA_sum xs hx k d).symm.trans (congrArg Prod.snd z)⟩
theorem finishH (xs d a ma) (hw:goodWidth xs) (hx:Matches iH recH 0 2110 xs)
 (u:assemble (xs.map (fun q=>hstat q d))=(a,ma)):
 pkN (XH xs d).toArray.reverse=a ∧ (∑j∈Finset.range 2110,actualH d j)=ma:=by
  have z:=(assemble_H xs d hw).symm.trans u
  exact ⟨congrArg Prod.fst z,(XH_sum xs hx d).symm.trans (congrArg Prod.snd z)⟩
end A344388.EndToEnd
