import Col818
namespace A344388.EndToEnd
open PackedTaylor Finset
structure Packet (x:List (List (LI×LI)))(y:List (List LI))(k:ℕ)(d:Direction) where
 a:ℕ
 h:ℕ
 v:ℕ
 ma:ℕ
 mh:ℕ
 packA:pkN (XA x k d).toArray=a
 packH:pkN (XH y d).toArray.reverse=h
 massA:(∑j∈range 1293,actualA d k j)=ma
 massH:(∑w∈range 2110,actualH d w)=mh
 cap:ma*mh<2^dg
 prod:((a*h) >>> (dg*1292))%2^(dg*818)=v
theorem selected_digit {x y k d}(hx:Matches Adata recA 0 1293 x)(hy:Matches iH recH 0 2110 y)
 (C:Packet x y k d)(U p pp b:ℕ)(hp:p<818)(hpp:pp<32)(he:p=32*b+pp)
 (eq:(C.v >>> (dg*(32*b)))%2^(dg*32)=U):
 Shared.dig U pp=(Kronecker.dot (actualA d k) (actualH d) 1293 818 p (2^dg):ℤ):=by
 let a:=(XA x k d).toArray
 let h:=(XH y d).toArray
 have an:a.size=1293:=by simp only [a,List.size_toArray,XA_len x hx]
 have hn:h.size=2110:=by simp only [h,List.size_toArray,XH_len y hy]
 have hsize:h.size=a.size+818-1:=by omega
 have prod:((pkN a*pkN h.reverse) >>> (dg*(a.size-1)))%2^(dg*818)=C.v:=by
   rw [C.packA,C.packH,an];exact C.prod
 have z:=Shared.chunk_dot a h 818 p pp b C.v U hsize hpp he hp prod eq
 have val:=dot_actual x y hx hy k p d
 exact z.trans (congrArg Int.ofNat val)
theorem cap_from_packet {x y k} (C:∀d,Packet x y k d):capOK k:=by
 have h (d): (∑j∈range 1293,actualA d k j)*(∑w∈range 2110,actualH d w)<2^dg:=by
   rw [(C d).massA,(C d).massH];exact (C d).cap
 exact ⟨h .pl,h .ph,h .ml,h .mh⟩
lemma rAt {s n:ℕ}{ys:List Shared.Row}(h:(List.range' s n).map iR=ys.map recR)(pp:ℕ)
 (hpp:pp<ys.length)(hlen:ys.length=n):
 iR (s+pp)=recR ys[pp]:=by
 rw [List.range'_eq_map_range,List.map_map] at h
 have q:=List.getElem_of_eq h (i:=pp) (by simpa [hlen] using hpp)
 simpa only [List.getElem_map,List.getElem_range,Function.comp_apply] using q
end A344388.EndToEnd
namespace A344388.EndToEnd
def widthTest (xs:List (List α)) := (List.range (xs.length-1)).all (fun j=>decide ((xs[j]!).length=32))
theorem width_good (xs:List (List α))(h:widthTest xs=true):goodWidth xs:=by
 intro j hj
 exact of_decide_eq_true (List.all_eq_true.mp h j (List.mem_range.mpr (by omega)))
end A344388.EndToEnd
set_option maxRecDepth 12000
namespace A344388.EndToEnd
open PackedTaylor Finset
def elemC (c:Shared.Chan):Direction→ℕ
 | .pl=>c.pl
 | .ph=>c.ph
 | .ml=>c.ml
 | .mh=>c.mh
theorem linkOne {x y k}(hx:Matches Adata recA 0 1293 x)(hy:Matches iH recH 0 2110 y)
 (C:∀d,Packet x y k d)(r:Shared.Row)(c:Shared.Chan)(s:ℤ)(p pp b:ℕ)
 (hp:p<818)(hpp:pp<32)(he:p=32*b+pp)(hs:s=idx (-4024) p)(er:Rdata s=recR r)
 (lo:c.lo=((C .pl).ma:ℤ)-(C .mh).ma)(hi:c.hi=((C .ph).ma:ℤ)-(C .ml).ma)
 (chunk:∀d,((C d).v >>> (dg*(32*b)))%2^(dg*32)=elemC c d):
 Shared.toBox (Shared.one c r s pp k)=cb k p:=by
 apply Shared.one_semantic c r p k pp s hs
 · rw [er];rfl
 · rw [er];rfl
 · simpa only [←(C .pl).massA,←(C .mh).massA,actualA] using lo
 · simpa only [←(C .ph).massA,←(C .ml).massA,actualA] using hi
 · exact selected_digit hx hy (C .pl) _ p pp b hp hpp he (chunk .pl)
 · exact selected_digit hx hy (C .ph) _ p pp b hp hpp he (chunk .ph)
 · exact selected_digit hx hy (C .ml) _ p pp b hp hpp he (chunk .ml)
 · exact selected_digit hx hy (C .mh) _ p pp b hp hpp he (chunk .mh)
noncomputable def Residual (p:ℕ):Prop:=
 |(∑j∈range 1293,Separable.qW j*Low.realData (Fixed.param (idx (-4024) p)) High.normG (Separable.v0 j))-
   High.Kreal High.hr (Real.exp (Fixed.param (idx (-4024) p)))-lbda|≤50020001/(10:ℝ)^16
theorem blockResidual {x y}(hx:Matches Adata recA 0 1293 x)(hy:Matches iH recH 0 2110 y)
 (nn:y.flatten.all (fun t=> decide (0≤t.l))=true)
 (C:∀k:Fin 7,∀d,Packet x y k.val d)(b:ℕ)(cs:List Shared.Chan)(rs:List Shared.Row)(pp n:ℕ)
 (hp:32*b+pp<818)(hu:pp<32)(hl:pp<rs.length)(len:rs.length=n)(cl:cs.length=7)
 (rows:(List.range' (32*b) n).map iR=rs.map recR)
 (ok:Shared.batchPass cs rs (-4024+4*(32*b:ℕ):ℤ)=true)
 (lo:∀k:Fin 7,cs[k.val].lo=((C k .pl).ma:ℤ)-(C k .mh).ma)
 (hi:∀k:Fin 7,cs[k.val].hi=((C k .ph).ma:ℤ)-(C k .ml).ma)
 (chunk:∀k:Fin 7,∀d,((C k d).v >>> (dg*(32*b)))%2^(dg*32)=elemC cs[k.val] d)
 (hhr:∀a∈Set.Icc 0 (Real.pi/2),|High.hr a|≤1): Residual (32*b+pp):=by
 have er:=rAt rows pp hl len
 let p:=32*b+pp
 let i:ℤ:= -4024+4*(32*b:ℕ)
 have hs:i+4*(pp:ℤ)=idx (-4024) p:=by simp only [i,idx,p,Nat.cast_add];ring
 have e:Rdata (idx (-4024) p)=recR rs[pp]:=er
 have r: Rdata (i+4*(pp:ℤ))=recR rs[pp]:=hs ▸ e
 have v:=Shared.row_gate cs rs i pp p hl ok cl (by rw [e];rfl) (by
    intro k hk
    exact linkOne hx hy (C ⟨k,hk⟩) rs[pp] cs[k] _ p pp b hp hu rfl hs r (lo ⟨k,hk⟩) (hi ⟨k,hk⟩) (chunk ⟨k,hk⟩))
 exact residual818_from_integer_gate p hp (fun k hk=>cap_from_packet (C ⟨k,hk⟩))
    (posA_agree x hx) (posH_agree y hy nn) (by rw [e];rfl) v hhr
#print axioms blockResidual
end A344388.EndToEnd
