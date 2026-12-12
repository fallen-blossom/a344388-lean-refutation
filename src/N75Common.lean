import N75Wide
import N75Data
import AllPackets
import MatchSetA
import MatchSetH
import RealCap
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace A344388.Cohort75
open EndToEnd PackedTaylor Fixed
def htiles : List (List LI) :=[h0,h15,h30,h45,h60]
def rtiles : List (List Shared.Row) :=[r0,r15,r30,r45,r60]
theorem match75h:Matches (Hdata (-752) 75) recH 0 75 htiles:=(matches_cons (s:=0) (n:=15) (m:=60) h0eq (matches_cons (s:=15) (n:=15) (m:=45) h15eq (matches_cons (s:=30) (n:=15) (m:=30) h30eq (matches_cons (s:=45) (n:=15) (m:=15) h45eq (matches_cons (s:=60) (n:=15) (m:=0) h60eq (matches_nil (Hdata (-752) 75) recH 75))))))
theorem match75r:Matches (fun j=> Rdata (idx (-752) j)) recR 0 75 rtiles:=(matches_cons (s:=0) (n:=15) (m:=60) r0eq (matches_cons (s:=15) (n:=15) (m:=45) r15eq (matches_cons (s:=30) (n:=15) (m:=30) r30eq (matches_cons (s:=45) (n:=15) (m:=15) r45eq (matches_cons (s:=60) (n:=15) (m:=0) r60eq (matches_nil (fun j=>Rdata (idx (-752) j)) recR 75))))))
theorem positive_front : htiles.flatten.all (fun x=>decide (0≤x.l))=true:=by decide +kernel
theorem hguard (w:ℕ)(hw:w<1367):(Hdata (-752) 75 w).2=true ∧ 0≤(HH75 w).lo:=by
 change (Hdata (-752) 75 w).2=true ∧ 0≤(Hdata (-752) 75 w).1.lo
 by_cases e:w<75
 · rw [matches_at match75h w e]
   constructor
   · rfl
   · exact of_decide_eq_true (List.all_eq_true.mp positive_front _ (List.getElem_mem _))
 · rw [align (by omega :75≤w)]
   exact posH_agree Htiles matchH nnH (w-75) (by omega)
theorem rguard (p:ℕ)(hp:p<75):(Rdata (idx (-752) p)).2.2.2=true:=by
 rw [show Rdata (idx (-752) p)=recR ((rtiles.flatten[p]'(by rw [matches_len match75r];exact hp))) from matches_at match75r p hp]
 rfl
theorem verified_rows_of_numeric (caps:∀k<7,capOK75 k)(p:ℕ)(hp:p<75)(h:finiteGate75 p):
 |(∑j∈Finset.range 1293,Separable.qW j*Low.realData (param (idx (-752) p)) High.normG (Separable.v0 j))-
  High.Kreal High.hr (Real.exp (param (idx (-752) p)))-lbda|≤50036/(10:ℝ)^13 :=
 residual818_from_integer_gate75 p hp caps (posA_agree Atiles matchA) hguard (rguard p hp) h realHrCap
#print axioms verified_rows_of_numeric
end A344388.Cohort75
namespace A344388.Cohort75
open PackedTaylor EndToEnd Finset
def hnew (d:Direction)(w:ℕ):ℕ:=match d with
 | .pl|.ml=>hl75 w
 | .ph|.mh=>hh75 w
lemma hnew_align (d:Direction)(w:ℕ):hnew d (75+w)=actualH d w:=by
 have h:=align (w:=75+w) (by omega)
 rw [show 75+w-75=w by omega] at h
 cases d <;> simp only [hnew,actualH,hl75,hh75,hl,hh,HH75,HH,h]
lemma frontcap: htiles.flatten.all (fun x=>decide (x.l.toNat≤10^22 ∧ x.h.toNat≤10^22))=true:=by decide +kernel
lemma hnew_cap (d:Direction)(w:ℕ)(hw:w<75):hnew d w ≤10^22:=by
 have h:=matches_at match75h w hw
 let x:=htiles.flatten[w]'(by rw [matches_len match75h];exact hw)
 have cap:x.l.toNat≤10^22 ∧ x.h.toNat≤10^22:=of_decide_eq_true (List.all_eq_true.mp frontcap x (List.getElem_mem _))
 cases d <;> simp only [hnew,hl75,hh75,HH75,h,recH,leafBox] <;> first | exact cap.1 | exact cap.2
lemma oldcap (k:Fin 7)(d:Direction): (globalPacket k d).ma ≤ 10^21 ∧ (globalPacket k d).mh ≤10^25:=by
 rcases k with ⟨k,hk⟩
 have kd:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6:=by omega
 rcases kd with h|h|h|h|h|h|h <;> subst k <;> cases d <;> decide +revert +kernel
lemma capDir (k:Fin 7)(d:Direction):
 (∑j∈range 1293,actualA d k j)*(∑j∈range 1367,hnew d j)<2^dg:=by
 have a: (∑j∈range 1293,actualA d k j)≤10^21:=(globalPacket k d).massA ▸ (oldcap k d).1
 have b: (∑j∈range 2110,actualH d j)≤10^25:=(globalPacket k d).massH ▸ (oldcap k d).2
 have c: (∑j∈range 1292,actualH d j) ≤ ∑j∈range 2110,actualH d j :=by
   exact sum_le_sum_of_subset_of_nonneg (range_subset.mpr (fun j hj=>mem_range.mpr (by omega))) (fun j _ _ => Nat.zero_le _)
 have f: (∑j∈range 75,hnew d j)≤ 75*10^22:=by
   calc _ ≤ ∑_j∈range 75,(10^22:ℕ):=sum_le_sum fun j hj=>hnew_cap d j (mem_range.mp hj)
        _ = _ :=by simp
 have f2:(∑j∈range 1367,hnew d j)≤75*10^22+10^25:=by
   change (∑j∈range (75+1292),hnew d j) ≤ _
   rw [sum_range_add];simp only [hnew_align]
   exact Nat.add_le_add f (c.trans b)
 exact (Nat.mul_le_mul a f2).trans_lt (by decide +kernel)
theorem allCaps75 (k:ℕ)(hk:k<7):capOK75 k:=
 ⟨capDir ⟨k,hk⟩ .pl,capDir ⟨k,hk⟩ .ph,capDir ⟨k,hk⟩ .ml,capDir ⟨k,hk⟩ .mh⟩
theorem onlyGateLeft (p:ℕ)(hp:p<75)(h:finiteGate75 p):
 |(∑j∈Finset.range 1293,Separable.qW j*Low.realData (Fixed.param (idx (-752) p)) High.normG (Separable.v0 j))-
  High.Kreal High.hr (Real.exp (Fixed.param (idx (-752) p)))-lbda|≤50036/(10:ℝ)^13 :=
 verified_rows_of_numeric allCaps75 p hp h
#print axioms onlyGateLeft
end A344388.Cohort75

set_option maxRecDepth 32768
namespace A344388.Shorten
open PackedTaylor
lemma smallFold (d:ℕ)(xs:List ℕ)(h:∀z∈xs,z<2^d):
 xs.foldr (fun x p=>x+(p <<< d)) 0 <(2^d)^xs.length:=by
 induction xs with
 | nil=>simp
 | cons z xs ih=>
   have hz:=h z (by simp)
   have hs:=ih (fun t ht=>h t (by simp [ht]))
   let T:=List.foldr (fun x p=>x+(p <<< d)) 0 xs
   change z+(T <<< d)<(2^d)^(xs.length+1)
   rw [Nat.shiftLeft_eq,pow_succ]
   have ll:(T+1)*(2^d)≤(2^d)^xs.length*(2^d):=Nat.mul_le_mul_right _ hs
   exact (show z+T*(2^d)<(T+1)*(2^d) by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm z];exact Nat.add_lt_add_left hz _).trans_le ll
lemma smallPack (xs:List ℕ)(h:∀z∈xs,z<2^dg):
 pkN xs.toArray <(2^dg)^xs.length:=by
 rw [pkN,←Array.foldr_toList,List.toList_toArray]
 exact smallFold dg xs h
theorem take_pack (xs:List ℕ)(n:ℕ)(h:∀z∈xs,z<2^dg):
 pkN (xs.take n).reverse.toArray=pkN xs.reverse.toArray >>> (dg*(xs.length-n)):=by
 have q:pkN xs.reverse.toArray=
      pkN (xs.drop n).reverse.toArray+(pkN (xs.take n).reverse.toArray <<< (dg*(xs.drop n).length)):=by
   have ap (a b: List ℕ):(a++b).toArray=a.toArray++b.toArray:=by simp
   conv_lhs=>rw [←List.take_append_drop n xs,List.reverse_append,ap,pk_append]
   simp
 have e:(xs.drop n).length=xs.length-n:=by simp
 have low:=smallPack (xs.drop n).reverse (by intro z hz;exact h z (List.mem_of_mem_drop (by simpa using hz)))
 simp only [List.length_reverse,e] at low
 rw [←Nat.pow_mul] at low
 rw [q,e,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt low,Nat.zero_add]
#print axioms take_pack
end A344388.Shorten
