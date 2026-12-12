import Analytic818
namespace A344388.CenterShift
open Real Finset A344388.Separable
lemma amp_two_gaussian (t r:ℝ):
 exp (-t^2/2)*exp (-r^2/2)*(exp (t*r)+exp (-(t*r))) =
 exp (-(t-r)^2/2)+exp (-(t+r)^2/2):=by
 rw [mul_add,←exp_add,←exp_add,←exp_add]; congr 1 <;> congr 1 <;> ring
lemma far_gaussian {a:ℝ}(ha:12≤|a|):exp (-a^2/2) ≤ 1/10^28:=by
 have q:72≤a^2/2:=by nlinarith [sq_abs a,mul_self_le_mul_self (by norm_num : (0:ℝ)≤12) ha]
 have e:(5/2:ℝ) ≤ exp 1:=by
   have h:=real_exp_bound (n:=5) (x:=1) (by norm_num)
   norm_num [Finset.sum_range_succ,Nat.factorial] at h
   linarith [(abs_le.mp h).1]
 have v:(10:ℝ)^28≤exp (72:ℝ):=by
   calc (10:ℝ)^28 ≤ (5/2:ℝ)^72 :=by norm_num
        _ ≤ (exp 1)^72:=pow_le_pow_left₀ (by norm_num) e _
        _ = exp 72:=by rw [←Real.exp_nat_mul];norm_num
 rw [show -a^2/2= -(a^2/2) by ring,Real.exp_neg,one_div]
 exact inv_anti₀ (by positivity) (v.trans (exp_le_exp.mpr q))
theorem far_pair {r t:ℝ} (hr:0≤r)(ht:0≤t)(hp:12≤|t-r|):
 exp (-t^2/2)*exp (-r^2/2)*(exp (t*r)+exp (-(t*r))) ≤ 2/10^28:=by
 have ht':12≤|t+r|:=by rw [abs_of_nonneg (by linarith)];exact hp.trans (abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩)
 rw [amp_two_gaussian]
 linarith [far_gaussian hp,far_gaussian ht']
lemma bounded_factor (s v:ℝ)(hl:-6≤s)(hu:s≤3)(hv:v≤4)
 (hb:∀x∈Set.Icc 0 (Real.pi/2), |High.hr x|≤1):
 |s+High.Kreal High.hr (exp (v-s))|≤15:=by
 have p:0≤log (1+exp (v-s)^2):=log_nonneg (by nlinarith [sq_nonneg (exp (v-s))])
 have le2:(exp (v-s))^2≤exp 20:=by rw [←Real.exp_nat_mul,Real.exp_le_exp];push_cast;linarith
 have e2:(2:ℝ)≤exp 2:=by linarith [add_one_le_exp (2:ℝ)]
 have e20:(1:ℝ)≤exp 20:=by rw [←exp_zero];exact exp_le_exp.mpr (by norm_num)
 have hh:1+exp (v-s)^2≤exp 22:=by
   rw [show (22:ℝ)=2+20 by norm_num,exp_add];nlinarith [mul_le_mul_of_nonneg_right e2 (by positivity : 0≤exp (20:ℝ))]
 have ll: log (1+exp (v-s)^2)≤22:= (log_le_log (by positivity) hh).trans_eq (log_exp 22)
 have h:= hb (arctan (exp (v-s))) ⟨arctan_nonneg.mpr (exp_pos _).le,(arctan_lt_pi_div_two _).le⟩
 unfold High.Kreal;rw [abs_of_pos (exp_pos _)]
 apply abs_le.mpr; exact ⟨by linarith [(abs_le.mp h).1],by linarith [(abs_le.mp h).2]⟩
lemma far_low_term (s v w:ℝ)(hl:-6≤s)(hu:s≤3)(hv:v≤4)(hw:|w|≤1/16)
 (hb:∀x∈Set.Icc 0 (Real.pi/2), |High.hr x|≤1) (hp:12≤|exp v-exp s|):
 |w*Low.realData s High.normG v|≤2/10^25:=by
 have h:=far_pair (exp_pos s).le (exp_pos v).le hp
 have f:=bounded_factor s v hl hu hv hb
 have gn:|High.normG|≤1:=by
   have a:=A344388.Scalar.normG_rational
   change |1/Real.sqrt (2*Real.pi)|≤1
   rcases abs_le.mp a with ⟨l,r⟩; apply abs_le.mpr;constructor <;> linarith
 have en:exp (1:ℝ)≤3:=by
   have ea:=real_exp_bound (n:=5) (x:=1) (by norm_num)
   norm_num [Finset.sum_range_succ,Nat.factorial] at ea
   linarith [(abs_le.mp ea).2]
 have e:exp v≤81:=by
   apply (exp_le_exp.mpr hv).trans
   calc exp (4:ℝ)=(exp 1)^4:=by rw [←exp_nat_mul];norm_num
        _≤(3:ℝ)^4:=pow_le_pow_left₀ (exp_pos _).le en 4
        _=81:=by norm_num
 let G:=exp (-(exp v)^2/2)*exp (-(exp s)^2/2)*(exp (exp v*exp s)+exp (-(exp v*exp s)))
 have g:0≤G:=by dsimp[G];positivity
 have eq:w*Low.realData s High.normG v=w*High.normG*exp v*G*(s+High.Kreal High.hr (exp (v-s))):=by
   unfold Low.realData High.Kreal;rw [abs_of_pos (exp_pos _),exp_add];dsimp [G];ring
 rw [eq,abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (exp_pos _),abs_of_nonneg g]
 have wg:=mul_le_mul hw gn (abs_nonneg _) (by norm_num)
 have wge:=mul_le_mul wg e (exp_pos _).le (by norm_num)
 have h': G≤2/10^28:=h
 have a:=mul_le_mul wge h' g (by norm_num)
 exact (mul_le_mul a f (abs_nonneg _) (by norm_num)).trans (by norm_num)
end A344388.CenterShift


noncomputable section
namespace A344388.WeightedWide
open Real Finset Separable
lemma moments14 (t:ℝ) : t^14*exp (-(t^2)/2) ≤ 645120 :=by
 have bound:=Real.pow_div_factorial_le_exp (x:=t^2/2) (by positivity) 7
 norm_num [Nat.factorial] at bound
 rw [show -(t^2)/2= -(t^2/2) by ring, exp_neg, ←div_eq_mul_inv]
 apply (div_le_iff₀ (exp_pos _)).mpr
 nlinarith [bound]
lemma wide_r {s:ℝ} (hs:s≤ -2):exp s≤3/22:=by
 have l:=Real.sum_le_exp_of_nonneg (x:=2) (by norm_num) 8
 norm_num [Finset.sum_range_succ,Nat.factorial] at l
 have h:(22/3:ℝ)≤exp 2:=by linarith
 apply (exp_le_exp.mpr hs).trans
 rw [exp_neg,inv_eq_one_div]
 exact (div_le_iff₀ (exp_pos _)).mpr (by linarith)
lemma wide_t {v:ℝ} (hv:v≤4):exp v≤55:=by
 have e:=real_exp_bound (n:=7) (x:=1) (by norm_num)
 norm_num [Finset.sum_range_succ,Nat.factorial] at e
 have h:exp 1≤68/25:=by linarith [(abs_le.mp e).2]
 apply (exp_le_exp.mpr hv).trans
 calc exp (4:ℝ)=(exp 1)^4:=by rw [←exp_nat_mul];norm_num
      _≤(68/25:ℝ)^4:=pow_le_pow_left₀ (exp_pos _).le h 4
      _≤55:=by norm_num
lemma pairErr14 (t r:ℝ)(ht:0≤t)(hr:0≤r)(hp:t*r≤15/2):
 |exp (t*r)+exp (-(t*r))-(expP 14 (t*r)+expP 14 (-(t*r)))|≤4*(t*r)^14/87178291200 :=by
 have htr:0≤t*r:=mul_nonneg ht hr
 have plus:=real_exp_bound (n:=14) (x:=t*r) (by rw [abs_of_nonneg htr];push_cast;linarith)
 have minus:=real_exp_bound (n:=14) (x:= -(t*r)) (by rw [abs_neg,abs_of_nonneg htr];push_cast;linarith)
 rw [abs_of_nonneg htr] at plus;rw [abs_neg,abs_of_nonneg htr] at minus
 norm_num [Nat.factorial] at plus minus
 rw [show exp (t*r)+exp (-(t*r))-(expP 14 (t*r)+expP 14 (-(t*r)))=
   (exp (t*r)-expP 14 (t*r))+(exp (-(t*r))-expP 14 (-(t*r))) by ring]
 apply (abs_add_le ..).trans; unfold expP;linarith
lemma weighted_pair14 (t r w:ℝ)(ht:0≤t)(hr:0≤r)(ht':t≤55)(hr':r≤3/22)
 (hw:|w|≤15/16):
 |w*t*exp (-(t^2)/2)*(exp (t*r)+exp (-(t*r))-(expP 14 (t*r)+expP 14 (-(t*r))))|≤12/10^16:=by
 have htr:t*r≤15/2:= (mul_le_mul ht' hr' hr (by norm_num)).trans (by norm_num)
 have b:=pairErr14 t r ht hr htr
 rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg ht,abs_of_pos (exp_pos _)]
 calc
  _ ≤ |w| *t*exp (-(t^2)/2)*(4*(t*r)^14/87178291200):=
        mul_le_mul_of_nonneg_left b (by positivity)
  _ = 4/87178291200 * |w| *t*r^14*(t^14*exp (-(t^2)/2)):=by ring
  _ ≤ (4/87178291200:ℝ)*(15/16)*55*(3/22)^14*645120:=by
    gcongr; exact moments14 t
  _ ≤ _:=by norm_num

open A344388.High A344388.Low A344388.CenterShift
theorem wide_sum {α:Type*}(F:Finset α)(s:ℝ)(v w:α→ℝ)
 (hs:-6≤s ∧ s ≤ -2)(hv:∀j∈F,v j≤4)(hw:∀j∈F,|w j|≤1/16)
 (hb:∀q∈Set.Icc 0 (π/2), |hr q|≤1):
 |(∑j∈F,w j*realData s normG (v j)) -
   ∑k∈range 7,(2*(exp (s+504/128))^(2*k)/(2*k).factorial)*
     ∑j∈F,Wt s (v j) (w j)*(exp (v j-504/128))^(2*k)|
   ≤ F.card * (12/10^16):=by
 let z:=exp (s+504/128)
 let y:=fun j=>exp (v j-504/128)
 have flat : (∑k∈range 7,(2*z^(2*k)/(2*k).factorial)*
      ∑j∈F,Wt s (v j) (w j)*(y j)^(2*k)) =
     ∑j∈F,Wt s (v j) (w j) * (expP 14 (exp (v j)*exp s) + expP 14 (-(exp (v j)*exp s))) :=by
   have hh (j): z*y j=exp (v j)*exp s:=by
     dsimp [z,y];rw [←exp_add,←exp_add];congr 1;ring
   calc _=∑j∈F,Wt s (v j) (w j)*sep 7 z (y j):=by
          simp only [sep,Finset.mul_sum];rw [sum_comm]
          apply sum_congr rfl;intro j hj;apply sum_congr rfl;intro k hk;ring
        _ =_:=by
          apply sum_congr rfl;intro j hj;rw [←paired,hh]
 change |(∑j∈F,_) - ∑k∈range 7,(2*z^(2*k)/(2*k).factorial)*∑j∈F,_|≤_
 rw [flat,←sum_sub_distrib]
 calc _ ≤ ∑j∈F,|w j*realData s normG (v j)-Wt s (v j) (w j)*(expP 14 (exp (v j)*exp s)+expP 14 (-(exp (v j)*exp s)))|:=Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑_∈F,(12/10^16:ℝ):=by
        apply sum_le_sum;intro j hj
        let T:=exp (v j);let R:=exp s
        let W:=w j*normG*exp (-R^2/2)*(s+Kreal hr (exp (v j-s)))
        have ng:|normG|≤1:=by
          have a:=A344388.Scalar.normG_rational
          change |1/Real.sqrt (2*Real.pi)|≤1
          rcases abs_le.mp a with ⟨l,r⟩; apply abs_le.mpr;constructor <;> linarith
        have g:exp (-R^2/2)≤1:=by rw [←exp_zero];apply exp_le_exp.mpr;nlinarith [sq_nonneg R]
        have fac:=bounded_factor s (v j) hs.1 (by linarith [hs.2]) (hv j hj) hb
        have hW:|W|≤15/16:=by
          dsimp only [W];rw [abs_mul,abs_mul,abs_mul,abs_of_pos (exp_pos _)]
          calc _ ≤ (1/16:ℝ)*1*1*15 :=by gcongr;exact hw j hj
               _ = _ := by ring
        have a:=weighted_pair14 T R W (exp_pos _).le (exp_pos _).le (wide_t (hv j hj)) (wide_r hs.2) hW
        convert a using 2 <;> first | rfl | (
          dsimp [W,T,R,realData,Wt,Kreal]
          rw [abs_of_pos (exp_pos _),exp_add];ring)
      _ = _ :=by simp
end A344388.WeightedWide
#print axioms A344388.WeightedWide.wide_sum
namespace A344388.PackedTaylor
open A344388.Fixed A344388.High A344388.Low A344388.Separable Finset Real
def HH75 (w:ℕ):Box := (Hdata (-752) 75 w).1
noncomputable def HReal75 (w:ℕ):ℝ:=4+Kreal hr (Real.exp (param (v w-idx (-752) 74)))
theorem h_endpoint75 (w:ℕ) (ho:(Hdata (-752) 75 w).2=true)(hl75:0≤(HH75 w).lo):
 ((HH75 w).lo.toNat:ℝ) ≤ (E:ℝ)*HReal75 w ∧ (E:ℝ)*HReal75 w≤((HH75 w).hi.toNat:ℝ):=by
 have b:encl E (HH75 w) (HReal75 w):=Hdata_real (-752) 75 w ho
 have hh75:0≤(HH75 w).hi:=le_trans hl75 (by exact_mod_cast b.1.trans b.2)
 have p (x:ℤ)(h:0≤x):(x.toNat:ℝ)=(x:ℝ):=by exact_mod_cast Int.toNat_of_nonneg h
 rw [p _ hl75,p _ hh75];exact b
theorem shifted_k_index75 (j p:ℕ)(hp:p<75):
 v (j+(75-1-p))-idx (-752) 74=v j-idx (-752) p:=by
 unfold v sampleIx idx
 push_cast [Nat.cast_sub (by omega : p≤74)]
 omega
def hl75 (w:ℕ):ℕ:=(HH75 w).lo.toNat
def hh75 (w:ℕ):ℕ:=(HH75 w).hi.toNat
noncomputable def cb75 (k p:ℕ):Box:=
 let i:=idx (-752) p
 let z:=(Rdata i).2.2.1;let g:=(Rdata i).1
 mult E g (mult E (mult E (rat E 2 (2*k).factorial) (pw z (2*k)))
 (add (packedZ 1293 75 p (2^dg) (pl k) (ph k) (ml k) (mh k) hl75 hh75)
   (mult E (rat E (i-512) 128) (packedM 1293 (pl k) (ph k) (ml k) (mh k)))))
noncomputable def capOK75 (k:ℕ):Prop:=
 ((∑j∈range 1293,pl k j)*(∑w∈range 1367,hl75 w)<2^dg) ∧
 ((∑j∈range 1293,ph k j)*(∑w∈range 1367,hh75 w)<2^dg) ∧
 ((∑j∈range 1293,ml k j)*(∑w∈range 1367,hl75 w)<2^dg) ∧
 ((∑j∈range 1293,mh k j)*(∑w∈range 1367,hh75 w)<2^dg)
theorem actual_channel75 (p k:ℕ) (hp:p<75) (ca:capOK75 k)
 (ag:∀j<1293,(Adata j).2.2=true)
 (hg:∀w<1367,(Hdata (-752) 75 w).2=true ∧ 0≤(HH75 w).lo)
 (rg:(Rdata (idx (-752) p)).2.2.2=true):
 encl E (cb75 k p)
   (Real.exp (-(Real.exp (param (idx (-752) p)))^2/2)*
    ((2*(Real.exp (param (idx (-752) p+504)))^(2*k)/(2*k).factorial)*
     ∑j∈range 1293,Alpha k j*(param (idx (-752) p)+Kreal hr
       (Real.exp (param (v j-idx (-752) p)))))):=by
 obtain ⟨c1,c2,c3,c4⟩:=ca
 obtain ⟨g,_,z⟩:=Rdata_real _ rg
 have H:=channel_encl 1293 75 p (2^dg) (by decide) (by decide) hp (by decide +kernel)
     (Alpha k) HReal75 (pl k) (ph k) (ml k) (mh k) hl75 hh75
     (fun j hj=>a_endpoint k j (ag j hj))
     (fun w hw=>h_endpoint75 w (hg w hw).1 (hg w hw).2)
     c1 c2 c3 c4 (idx (-752) p) k _ _ _ _ z g
 have E0:(∑j∈range 1293,Alpha k j*(HReal75 (j+(75-1-p))+((idx (-752) p:ℝ)/128-4)))=
    ∑j∈range 1293,Alpha k j*(param (idx (-752) p)+Kreal hr
       (Real.exp (param (v j-idx (-752) p)))):=by
   apply sum_congr rfl;intro j hj
   simp only [HReal75,shifted_k_index75 j p hp,param]
   ring
 rw [E0] at H;exact H
#print axioms actual_channel75
noncomputable def Rsum75 (p:ℕ):Box:=
 let i:=idx (-752) p
 sub (sub ⟨(∑k∈range 7,(cb75 k p).lo),(∑k∈range 7,(cb75 k p).hi)⟩ (Rdata i).2.1)
     (rat E 5588262330844 (10^14))
noncomputable def finiteGate75 (p:ℕ):Prop:=
 (-cut)*E ≤ (Rsum75 p).lo*targetDen ∧ (Rsum75 p).hi*targetDen≤cut*E
theorem residual818_from_integer_gate75 (p:ℕ) (hp:p<75) (hcv:∀k<7,capOK75 k)
 (ag:∀j<1293,(Adata j).2.2=true)
 (hg:∀w<1367,(Hdata (-752) 75 w).2=true ∧ 0≤(HH75 w).lo)
 (rg:(Rdata (idx (-752) p)).2.2.2=true) (gate:finiteGate75 p)
 (hhr:∀ x∈Set.Icc 0 (π/2),|hr x|≤1):
 |(∑j∈range 1293,qW j*realData (param (idx (-752) p)) normG (v0 j)) -
   Kreal hr (exp (param (idx (-752) p)))-lbda|≤50036/(10:ℝ)^13:=by
 let i:=idx (-752) p
 let g:=exp (-(exp (param i))^2/2)
 let z:=exp (param (i+504))
 let f:=fun k:ℕ=>g*((2*z^(2*k)/(2*k).factorial)*(∑ j∈range 1293,Alpha k j*
                     (param i+Kreal hr (exp (param (v j-i))))))
 let st:=∑k∈range 7,f k
 have ce:∀k∈range 7,encl E (cb75 k p) (f k):=fun k hk=>actual_channel75 p k hp (hcv k (mem_range.mp hk)) ag hg rg
 have se:encl E ⟨(∑k∈range 7,(cb75 k p).lo),(∑k∈range 7,(cb75 k p).hi)⟩ st:=by
   unfold encl st;push_cast;rw [mul_sum]
   exact ⟨sum_le_sum (fun k hk=>(ce k hk).1),sum_le_sum (fun k hk=>(ce k hk).2)⟩
 have lam:encl E (rat E 5588262330844 (10^14)) lbda:=by
   convert rat_encl E 5588262330844 (10^14) (by decide +kernel) using 1;norm_num [lbda]
 have ebase:= (Rdata_real i rg).2.1
 have sr:encl E (Rsum75 p) (st-Kreal hr (exp (param i))-lbda):=sub_encl (sub_encl se ebase) lam
 have er:|st-Kreal hr (exp (param i))-lbda|≤(500200000:ℝ)/10^17:=by
   obtain ⟨hl75,hh75⟩:=gate
   change (-500200000:ℤ)*E≤(Rsum75 p).lo*10^17 at hl75
   change (Rsum75 p).hi*10^17≤500200000*E at hh75
   have l:(-500200000:ℝ)*E≤(Rsum75 p).lo*10^17:=by exact_mod_cast hl75
   have u:(Rsum75 p).hi*(10^17:ℝ)≤500200000*E:=by exact_mod_cast hh75
   have e:0<(E:ℝ):=by exact_mod_cast epos
   rw [abs_le];constructor
   · apply (mul_le_mul_iff_right₀ e).mp
     have:=sr.1;linarith
   · apply (mul_le_mul_iff_right₀ e).mp
     have:=sr.2;linarith
 have irr : -752 ≤ i ∧ i ≤ -456:=by unfold i idx;omega
 have rr : -6≤(i:ℝ)/128 ∧ (i:ℝ)/128≤ -2 :=by
   obtain ⟨hl75,hu⟩ := irr
   have a : (-752:ℝ) ≤ (i:ℝ) :=by exact_mod_cast hl75
   have b:(i:ℝ)≤ -456:=by exact_mod_cast hu
   constructor <;> linarith
 have q:=A344388.WeightedWide.wide_sum (range 1293) ((i:ℝ)/128) v0 qW rr (by
    intro j hj
    have aj:(j:ℝ)≤1292:=by exact_mod_cast (show j≤1292 by have:=mem_range.mp hj;omega)
    unfold v0 sampleIx;push_cast;linarith) (fun j _=>weights_budget 1264 j) hhr
 simp only [Finset.card_range,Nat.cast_ofNat] at q
 have ff:(∑k∈range 7,(2*(exp ((i:ℝ)/128+504/128))^(2*k)/(2*k).factorial)*
       ∑j∈range 1293,Wt ((i:ℝ)/128) (v0 j) (qW j)*(exp (v0 j-504/128))^(2*k))=st:=by
   unfold st f
   apply sum_congr rfl;intro k hk
   have e:exp ((i:ℝ)/128 + 504/128)=z:=by unfold z param;push_cast;ring_nf
   rw [e,←mul_assoc,Finset.mul_sum,Finset.mul_sum]
   apply sum_congr rfl;intro j hj
   simp only [Wt,Alpha,v0,qW,g,param,idx,v,Int.cast_sub,Int.cast_ofNat]
   push_cast
   ring_nf
 rw [ff] at q
 change |(∑j∈range 1293,qW j*realData (param i) normG (v0 j))-Kreal hr (exp (param i))-lbda|≤_
 have ee: (∑j∈range 1293,qW j*realData (param i) normG (v0 j))-Kreal hr (exp (param i))-lbda=
    ((∑j∈range 1293,qW j*realData (param i) normG (v0 j))-st)+(st-Kreal hr (exp (param i))-lbda):=by ring
 rw [ee]
 apply (abs_add_le ..).trans
 change |(∑j∈range 1293,qW j*realData ((i:ℝ)/128) normG (v0 j))-st|+_≤_

 linarith
#print axioms residual818_from_integer_gate75
end A344388.PackedTaylor
