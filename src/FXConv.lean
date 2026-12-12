import FXData
import FXFold
import FXWhole
set_option maxRecDepth 18000
namespace A344388.FineRun
open Fixed PackedTaylor FinalFine Kronecker Finset
def edgeU (k:ℕ):ℕ:=min 5085 (ri k+1)
def edgeL (k:ℕ):ℕ:=min (edgeU k) (li k)
def ap (c:ℕ→Column)(k j:ℕ):Box:=SafePack.clamp (-E) E (aRead c k j)
def hm (h:ℕ→Box)(j:ℕ):Box:=SafePack.clamp 0 (16*E) (h j)
def proj (r:ℕ)(b:Box):ℕ:=match r with
| 0=>b.lo.toNat
| 1=>b.hi.toNat
| 2=>(-b.hi).toNat
| _=>(-b.lo).toNat
def fallback (r:ℕ):ℕ:=proj r ⟨-1,1⟩
theorem ap_out (c:ℕ→Column)(k j:ℕ)(hj:j<5085)(outside:j<edgeL k∨edgeU k≤j):ap c k j=⟨-1,1⟩:=by
 have nh:¬hit k j:=by
   change ¬(li k≤j ∧ j≤ri k)
   unfold edgeL edgeU at outside;omega
 unfold ap aRead;rw [if_neg nh];decide +kernel
def pka (c:ℕ→Column)(k r:ℕ):ℕ:=
 FoldAt.piece 200 (fun j=>proj r (ap c k j)) 5085 (edgeL k) (edgeU k) (fallback r)
def msa (c:ℕ→Column)(k r:ℕ):ℕ:=
 FoldAt.pieceMass (fun j=>proj r (ap c k j)) 5085 (edgeL k) (edgeU k) (fallback r)
def pkh (h:ℕ→Box)(r:ℕ):ℕ:=FoldAt.pack 200 (fun j=>proj r (hm h (5981-1-j))) 0 5981
theorem pkAc (c:ℕ→Column)(k r:ℕ):
 pka c k r=∑j∈range 5085,proj r (ap c k j)*D^j:=by
 have h:=FoldAt.piece_eq 200 (fun j=>proj r (ap c k j)) 5085 (edgeL k) (edgeU k) (fallback r)
   (min_le_left ..) (min_le_left ..) (by decide +kernel) (fun j hj out=>congrArg (proj r) (ap_out c k j hj out))
 simpa only [pka,FoldAt.sumD,zero_add,D] using h
theorem msAc (c:ℕ→Column)(k r:ℕ):msa c k r=∑j∈range 5085,proj r (ap c k j):=
 FoldAt.pieceMass_eq _ _ _ _ _ (min_le_left ..) (min_le_left ..)
   (fun j hj out=>congrArg (proj r) (ap_out c k j hj out))
theorem pkHc (h:ℕ→Box)(r:ℕ):
 pkh h r=∑w∈range 5981,proj r (hm h w)*D^(5980-w):=FoldAt.revPack_eq 200 5981 (fun j=>proj r (hm h j))
def get200 (z p:ℕ):ℕ:=(z >>> (200*(5084+p)))%D
theorem getDot (c:ℕ→Column)(h:ℕ→Box)(k r t p:ℕ):
 get200 (pka c k r*pkh h t) p = dot (fun j=>proj r (ap c k j)) (fun w=>proj t (hm h w)) 5085 897 p D:=by
 unfold get200 dot
 rw [pkAc,pkHc,Nat.shiftRight_eq_div_pow,Nat.pow_mul]
 rfl
structure Convs where
 pll:ℕ
 uhh:ℕ
 bll:ℕ
 bhh:ℕ
 mass:Box
def assess (c:ℕ→Column)(k:ℕ)(Hlo Hhi:ℕ):Convs:=
 ⟨pka c k 0*Hlo,pka c k 1*Hhi,pka c k 2*Hlo,pka c k 3*Hhi,
   ⟨(msa c k 0:ℤ)-msa c k 3,(msa c k 1:ℤ)-msa c k 2⟩⟩
def evalZ (b:Convs)(p:ℕ):Box:=
 ⟨((get200 b.pll p:ℤ)-get200 b.bhh p)/E,
    up ((get200 b.uhh p:ℤ)-get200 b.bll p) E⟩
def evalC (c:ℕ→Column)(k p:ℕ):Box:=mult E (mult E (exactInt E 2) (weightB k)) (pRead c k (p+4096))
def evalB (c:ℕ→Column)(k p:ℕ)(b:Convs):Box:=mult E (evalC c k p)
 (add (evalZ b p) (mult E (rat E (iFine p-512) 128) b.mass))
theorem evalCol (c:ℕ→Column)(hc:∀j,j<5074→authentic j (c j))(h:ℕ→Box)
 (hh:∀w,w<5981→(ha w).ok=true ∧ h w=hv w)(hrB:∀a∈Set.Icc 0 (Real.pi/2),|High.hr a|≤1)
 (k p:ℕ): evalB c k p (assess c k (pkh h 0) (pkh h 1))=colBox (exactData c hc h hh hrB) k p:=by
 let G:=exactData c hc h hh hrB
 let b:=assess c k (pkh h 0) (pkh h 1)
 have zm:evalZ b p=packedZ 5085 897 p D (al G k) (au G k) (bl G k) (bu G k) (mlH G) (muH G):=by
   unfold b evalZ assess packedZ
   dsimp only
   rw [getDot,getDot,getDot,getDot]
   rfl
 have mm:b.mass=packedM 5085 (al G k) (au G k) (bl G k) (bu G k):=by
   unfold b assess packedM
   dsimp only
   rw [msAc,msAc,msAc,msAc]
   rfl
 change mult E (evalC c k p) (add (evalZ b p) (mult E _ b.mass))=_
 rw [zm,mm]
 rfl
#print axioms getDot
#print axioms evalCol
end A344388.FineRun
