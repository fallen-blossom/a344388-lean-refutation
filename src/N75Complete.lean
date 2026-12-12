import N75Common
import N75Numeric
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.Cohort75
open EndToEnd PackedTaylor Finset
def fLs (d:Direction):List ℕ:=htiles.flatten.map (onH d)
def oldLs (d:Direction):List ℕ:=XH Htiles d
def nLs (d:Direction):List ℕ:=fLs d++(oldLs d).take 1292
def peak (d:Direction):ℕ:=match d with
 | .pl|.ml=>Num.hlo
 | .ph|.mh=>Num.hhi
def oldPeak (d:Direction):ℕ:=match d with
 | .pl|.ml=>h0pl
 | .ph|.mh=>h0ph
def fPeak (d:Direction):ℕ:=match d with
 | .pl|.ml=>Num.hflo
 | .ph|.mh=>Num.hfhi
lemma oldLength (d:Direction):(oldLs d).length=2110:=XH_len _ matchH d
lemma frontLength (d:Direction):(fLs d).length=75:=by simpa only [fLs,List.length_map] using (matches_len match75h)
lemma newLength (d:Direction):(nLs d).length=1367:=by rw [nLs,List.length_append,frontLength,List.length_take,oldLength]; rfl
lemma oldBound (d:Direction)(z:ℕ)(hz:z∈oldLs d):z<2^dg:=by
 obtain ⟨j,hj,e⟩:=List.getElem_of_mem hz
 have j':j<2110:=(oldLength d) ▸ hj
 have h:(oldLs d)[j]! =actualH d j:=XH_at _ matchH d j j'
 have zer := Finset.single_le_sum (f:=actualH d) (fun i _=>Nat.zero_le _) (Finset.mem_range.mpr j')
 rw [←h,getElem!_pos (oldLs d) j hj,e] at zer
 have big:(∑ j∈range 2110,actualH d j) ≤ 10^25:=(globalPacket ⟨0,by decide⟩ d).massH ▸ (oldcap ⟨0,by decide⟩ d).2
 exact (zer.trans big).trans_lt (by decide +kernel)
lemma oldPeak_val (d:Direction):pkN (oldLs d).reverse.toArray=oldPeak d:=by
 have e (xs:List ℕ):xs.reverse.toArray=xs.toArray.reverse:=by simp
 rw [e]
 cases d with
 | pl=>exact SH0ple.1
 | ph=>exact SH0phe.1
 | ml=>exact SH0ple.1
 | mh=>exact SH0phe.1
lemma frontPeak_val (d:Direction):pkN (fLs d).reverse.toArray=fPeak d:=by
 have eq: htiles.flatten=Num.front:=by simp only [htiles,Num.front,List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]
 have lo:onH .pl=(fun x:LI=>x.l.toNat):=rfl
 have lo2:onH .ml=(fun x:LI=>x.l.toNat):=rfl
 have hi:onH .ph=(fun x:LI=>x.h.toNat):=rfl
 have hi2:onH .mh=(fun x:LI=>x.h.toNat):=rfl
 cases d <;> simp only [fLs,eq,fPeak, Num.hflo,Num.hfhi,lo,lo2,hi,hi2]
lemma newPeak_val (d:Direction):pkN (nLs d).reverse.toArray=peak d:=by
 have t:=Shorten.take_pack (oldLs d) 1292 (oldBound d)
 rw [oldLength,oldPeak_val] at t
 have e (a b:List ℕ):(a++b).toArray=a.toArray++b.toArray:=by simp
 unfold nLs;rw [List.reverse_append,e,pk_append,t,frontPeak_val]
 simp only [List.size_toArray,List.length_reverse,List.length_take,oldLength]
 cases d <;> rfl
lemma nLsAt (d:Direction)(w:ℕ)(hw:w<1367):(nLs d)[w]! =(hnew d w):=by
 rw [getElem!_pos (nLs d) w (by rw [newLength];exact hw)]
 by_cases e:w<75
 · unfold nLs
   rw [List.getElem_append_left (by rw [frontLength];exact e)]
   simp only [fLs,List.getElem_map]
   have h:=matches_at match75h w e
   cases d <;> simp only [onH,hnew,hl75,hh75,HH75,h,recH,leafBox]
 · unfold nLs
   rw [List.getElem_append_right (by rw [frontLength];omega), List.getElem_take]
   have g : w-(fLs d).length<(oldLs d).length:=by rw [frontLength,oldLength];omega
   rw [←getElem!_pos (oldLs d) _ g,frontLength]
   have w':w-75<2110:=by omega
   have h:=XH_at _ matchH d (w-75) w'
   have e':w-75<(oldLs d).length:=by rw [oldLength];exact w'
   change (XH Htiles d)[w-75]! = hnew d w
   rw [h,show hnew d w=hnew d (75+(w-75)) from congrArg (hnew d) (by omega),hnew_align]
#print axioms newPeak_val
#print axioms nLsAt
end A344388.Cohort75
namespace A344388.Cohort75
open EndToEnd PackedTaylor Finset
lemma dot75 (k:Fin 7)(p:ℕ)(d:Direction):
 Kronecker.dot (fun j=>(XA Atiles k d).toArray[j]!) (fun w=>(nLs d).toArray[w]!) (XA Atiles k d).toArray.size 75 p (2^dg)
 =Kronecker.dot (actualA d k) (hnew d) 1293 75 p (2^dg):=by
 rw [List.size_toArray,XA_len _ matchA]
 unfold Kronecker.dot
 have a: (∑j∈range 1293,(XA Atiles k d).toArray[j]!*(2^dg)^j) =
    ∑j∈range 1293,actualA d k j*(2^dg)^j:=by
   apply sum_congr rfl;intro j hj
   simp [XA_at Atiles matchA k d j (mem_range.mp hj)]
 have h: (∑w∈range (1293+75-1),(nLs d).toArray[w]!*(2^dg)^(1293+75-2-w))=
    ∑w∈range (1293+75-1),hnew d w*(2^dg)^(1293+75-2-w):=by
   apply sum_congr rfl;intro w hw
   simp [nLsAt d w (mem_range.mp hw)]
 rw [a,h]
lemma extracted (k:Fin 7)(p:ℕ)(d:Direction):
 getd ((globalPacket k d).a*peak d) (1292+p)=
 Kronecker.dot (actualA d k) (hnew d) 1293 75 p (2^dg):=by
 let a:=(XA Atiles k d).toArray
 let h:=(nLs d).toArray
 have na:a.size=1293:=by simp only [a,List.size_toArray,XA_len _ matchA]
 have nh:h.size=1367:=by simp only [h,List.size_toArray,newLength]
 have aa:pkN a=(globalPacket k d).a:=(globalPacket k d).packA
 have hh:pkN h.reverse=peak d:=by simpa [h] using newPeak_val d
 have z:=extract_dot a h 75 p (by omega)
 have zz:Kronecker.dot (fun j=>a[j]!) (fun w=>h[w]!) a.size 75 p (2^dg)=
    Kronecker.dot (actualA d k) (hnew d) 1293 75 p (2^dg):=dot75 k p d
 rw [zz,aa,hh,na] at z
 exact z
lemma loc_digit (a h b pp:ℕ)(hpp:pp<15):
 Shared.dig (Num.loc a h b) pp = (getd (a*h) (1292+b+pp):ℤ):=by
 unfold Shared.dig Num.loc getd
 simp only [Nat.shiftRight_eq_div_pow]
 push_cast
 apply congrArg Int.ofNat
 change (((a*h)/2^(168*(1292+b)))%2^(168*15))/(2^(168*pp))%2^168=(a*h)/2^(168*(1292+b+pp))%2^168
 simp only [Nat.pow_mul]
 exact slice_digit (a*h) (1292+b) pp 15 (2^168) hpp
lemma actual_digit (k:Fin 7)(b pp:ℕ)(hpp:pp<15)(d:Direction):
 Shared.dig (Num.loc (globalPacket k d).a (peak d) b) pp =
  (Kronecker.dot (actualA d k) (hnew d) 1293 75 (b+pp) (2^dg):ℤ):=by
 rw [loc_digit _ _ _ _ hpp,Nat.add_assoc,extracted]
#print axioms actual_digit
end A344388.Cohort75

namespace A344388.Shared
open Finset A344388.PackedTaylor
lemma row_semantic75 (cs:List Chan)(r:Row)(i:ℤ)(pp p:ℕ)
 (hh:cs.length=7)(base:toBox r.base=(Rdata (idx (-752) p)).2.1)
 (cc:∀k, (hk:k<7)→ toBox (one cs[k] r i pp k)=cb75 k p):
 toBox (out cs r i pp)=Rsum75 p:=by
 let f:=fun k:ℕ=>if h:k<cs.length then one cs[k] r i pp k else ⟨0,0⟩
 change toBox (sub (sub ((List.range 7).foldl (fun a k=>add a (f k)) ⟨0,0⟩) r.base) _) = _
 rw [operational_sum f 7,toBox_sub,toBox_sub,base]
 unfold Rsum75
 congr 2
 · apply congrArg₂ A344388.Fixed.Box.mk
   · change (∑j∈range 7,(f j).l)=(∑j∈range 7,(cb75 j p).lo)
     apply sum_congr rfl;intro k hk
     have H:=mem_range.mp hk
     simpa only [f,toBox,dif_pos (show k<cs.length by omega)] using congrArg A344388.Fixed.Box.lo (cc k H)
   · change (∑j∈range 7,(f j).h)=(∑j∈range 7,(cb75 j p).hi)
     apply sum_congr rfl;intro k hk
     have H:=mem_range.mp hk
     simpa only [f,toBox,dif_pos (show k<cs.length by omega)] using congrArg A344388.Fixed.Box.hi (cc k H)
theorem row_gate75 (cs:List Chan)(rs:List Row)(i:ℤ)(pp p:ℕ)(hp:pp<rs.length)
 (hb:batchPass cs rs i=true)(hc:cs.length=7)(base:toBox rs[pp].base=(Rdata (idx (-752) p)).2.1)
 (cc:∀k,(hk:k<7)→ toBox (one cs[k] rs[pp] (i+4*(pp:ℤ)) pp k)=cb75 k p):
 finiteGate75 p:=by
 have Z:=projected cs rs i hb pp hp
 have E0:=row_semantic75 cs rs[pp] _ pp p hc base cc
 simpa only [finiteGate75,←E0,toBox,targetDen,cut,PackedTaylor.E,Shared.E] using Z
theorem one_semantic75 (c:Chan)(r:Row)(p k pp:ℕ)(s:ℤ)
 (hs:s=idx (-752) p)
 (gg:toBox r.g=(Rdata s).1)(zz:toBox r.z=(Rdata s).2.2.1)
 (mlow:c.lo=((∑j∈range 1293,pl k j:ℕ):ℤ)-(∑j∈range 1293,mh k j:ℕ))
 (mhigh:c.hi=((∑j∈range 1293,ph k j:ℕ):ℤ)-(∑j∈range 1293,ml k j:ℕ))
 (d1:dig c.pl pp=(Kronecker.dot (pl k) hl75 1293 75 p (2^dg):ℤ))
 (d2:dig c.ph pp=(Kronecker.dot (ph k) hh75 1293 75 p (2^dg):ℤ))
 (d3:dig c.ml pp=(Kronecker.dot (ml k) hl75 1293 75 p (2^dg):ℤ))
 (d4:dig c.mh pp=(Kronecker.dot (mh k) hh75 1293 75 p (2^dg):ℤ)):
 toBox (one c r s pp k)=cb75 k p:=by
 have z0 (a:I):toBox (add ⟨0,0⟩ a)=toBox a:=by simp [toBox,add]
 simp only [one,z0,box_mul,box_add,box_rat,box_power,fact_nat,gg,zz,d1,d2,d3,d4,mlow,mhigh,hs]
 rfl
#print axioms one_semantic75
end A344388.Shared


namespace A344388.Cohort75
open EndToEnd PackedTaylor Fixed Finset
theorem rowAt75 {s n:ℕ}{ys:List Shared.Row}(h:(List.range' s n).map (fun p=>Rdata (idx (-752) p))=ys.map recR)(pp:ℕ)
 (hpp:pp<ys.length)(hlen:ys.length=n):
 Rdata (idx (-752) (s+pp))=recR ys[pp]:=by
 rw [List.range'_eq_map_range,List.map_map] at h
 have q:=List.getElem_of_eq h (i:=pp) (by simpa [hlen] using hpp)
 simpa only [List.getElem_map,List.getElem_range,Function.comp_apply] using q
lemma ccSize (b:ℕ):(Num.cc b).length=7:=rfl
def ch (b:ℕ)(k:Fin 7):Shared.Chan := (Num.cc b)[k.val]'(by rw [ccSize];exact k.isLt)
lemma binding (b:ℕ)(k:Fin 7)(d:Direction):
 elemC (ch b k) d=Num.loc (globalPacket k d).a (peak d) b:=by
 rcases k with ⟨k,hk⟩
 have kd:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6:=by omega
 rcases kd with h|h|h|h|h|h|h <;> subst k <;> cases d <;> rfl
lemma chmass (b:ℕ)(k:Fin 7):
 (ch b k).lo=((globalPacket k .pl).ma:ℤ)-(globalPacket k .mh).ma ∧
 (ch b k).hi=((globalPacket k .ph).ma:ℤ)-(globalPacket k .ml).ma:=by
 rcases k with ⟨k,hk⟩
 have kd:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6:=by omega
 rcases kd with h|h|h|h|h|h|h <;> subst k <;> constructor <;> rfl
lemma dgActual (b pp:ℕ)(hpp:pp<15)(k:Fin 7)(d:Direction):
 Shared.dig (elemC (ch b k) d) pp =
 (Kronecker.dot (actualA d k) (hnew d) 1293 75 (b+pp) (2^dg):ℤ):=by
 rw [binding];exact actual_digit _ _ _ hpp _
theorem fromBlock (b pp:ℕ)(ys:List Shared.Row)(hp:pp<15)(hys:ys.length=15)
 (ok:Shared.batchPass (Num.cc b) ys (-752+4*(b:ℤ))=true)
 (rs:(List.range' b 15).map (fun p=>Rdata (idx (-752) p))=ys.map recR):finiteGate75 (b+pp):=by
 have hy:pp<ys.length:=hys ▸ hp
 have r:=rowAt75 rs pp hy hys
 let s:ℤ:=-752+4*(b:ℤ)
 have e:s+4*(pp:ℤ)=idx (-752) (b+pp):=by unfold s idx;push_cast;ring
 have r':Rdata (s+4*(pp:ℤ))=recR ys[pp]:=e ▸ r
 apply Shared.row_gate75 (Num.cc b) ys s pp (b+pp) hy ok (ccSize b) (by rw [r];rfl)
 intro k hk
 let K:Fin 7:=⟨k,hk⟩
 apply Shared.one_semantic75 (ch b K) ys[pp] (b+pp) k pp _ e (by rw [r'];rfl) (by rw [r'];rfl)
 · simpa only [←(globalPacket K .pl).massA,←(globalPacket K .mh).massA,actualA] using (chmass b K).1
 · simpa only [←(globalPacket K .ph).massA,←(globalPacket K .ml).massA,actualA] using (chmass b K).2
 · exact dgActual b pp hp K .pl
 · exact dgActual b pp hp K .ph
 · exact dgActual b pp hp K .ml
 · exact dgActual b pp hp K .mh
theorem everyNumericGate (p:ℕ)(hp:p<75):finiteGate75 p:=by
 by_cases h:p<15
 · have e:0+(p-0)=p:=by omega
   exact e ▸ fromBlock 0 (p-0) r0 (by omega) rfl Num.gate0 r0eq
 by_cases h:p<30
 · have e:15+(p-15)=p:=by omega
   exact e ▸ fromBlock 15 (p-15) r15 (by omega) rfl Num.gate15 r15eq
 by_cases h:p<45
 · have e:30+(p-30)=p:=by omega
   exact e ▸ fromBlock 30 (p-30) r30 (by omega) rfl Num.gate30 r30eq
 by_cases h:p<60
 · have e:45+(p-45)=p:=by omega
   exact e ▸ fromBlock 45 (p-45) r45 (by omega) rfl Num.gate45 r45eq
 have e:60+(p-60)=p:=by omega
 exact e ▸ fromBlock 60 (p-60) r60 (by omega) rfl Num.gate60 r60eq
theorem residual75 (p:ℕ)(hp:p<75):
 |(∑j∈Finset.range 1293,Separable.qW j*Low.realData (param (idx (-752) p)) High.normG (Separable.v0 j))-
  High.Kreal High.hr (Real.exp (param (idx (-752) p)))-lbda|≤50036/(10:ℝ)^13 :=
 onlyGateLeft p hp (everyNumericGate p hp)
#print axioms residual75
end A344388.Cohort75
