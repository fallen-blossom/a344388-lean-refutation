import AllPackets
import FinalB22
import RealCap
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.EndToEnd
open PackedTaylor Fixed
theorem clo22 (k:Fin 7):(cs22[k.val]'(by change k.val<7;exact k.isLt)).lo=((globalPacket k .pl).ma:ℤ)-(globalPacket k .mh).ma:=by
   rcases k with ⟨k,h⟩
   have dis:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6:=by omega
   rcases dis with h|h|h|h|h|h|h <;> subst k
   · rfl
   · rfl
   · rfl
   · rfl
   · rfl
   · rfl
   · rfl
theorem chi22 (k:Fin 7):(cs22[k.val]'(by change k.val<7;exact k.isLt)).hi=((globalPacket k .ph).ma:ℤ)-(globalPacket k .ml).ma:=by
   rcases k with ⟨k,h⟩
   have dis:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6:=by omega
   rcases dis with h|h|h|h|h|h|h <;> subst k
   · rfl
   · rfl
   · rfl
   · rfl
   · rfl
   · rfl
   · rfl
theorem cseg22 (k:Fin 7)(d:Direction):((globalPacket k d).v >>> (dg*(32*22)))%2^(dg*32)=elemC (cs22[k.val]'(by change k.val<7;exact k.isLt)) d:=by
   rcases k with ⟨k,h⟩
   have dis:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6:=by omega
   rcases dis with h|h|h|h|h|h|h <;> subst k
   · cases d
     · change (vc0pl >>> (5376*22))%2^5376=V0pl_22
       exact Shared.pieces_spec s0pl 22 (by decide)
     · change (vc0ph >>> (5376*22))%2^5376=V0ph_22
       exact Shared.pieces_spec s0ph 22 (by decide)
     · change (vc0ml >>> (5376*22))%2^5376=V0ml_22
       exact Shared.pieces_spec s0ml 22 (by decide)
     · change (vc0mh >>> (5376*22))%2^5376=V0mh_22
       exact Shared.pieces_spec s0mh 22 (by decide)
   · cases d
     · change (vc1pl >>> (5376*22))%2^5376=V1pl_22
       exact Shared.pieces_spec s1pl 22 (by decide)
     · change (vc1ph >>> (5376*22))%2^5376=V1ph_22
       exact Shared.pieces_spec s1ph 22 (by decide)
     · change (vc1ml >>> (5376*22))%2^5376=V1ml_22
       exact Shared.pieces_spec s1ml 22 (by decide)
     · change (vc1mh >>> (5376*22))%2^5376=V1mh_22
       exact Shared.pieces_spec s1mh 22 (by decide)
   · cases d
     · change (vc2pl >>> (5376*22))%2^5376=V2pl_22
       exact Shared.pieces_spec s2pl 22 (by decide)
     · change (vc2ph >>> (5376*22))%2^5376=V2ph_22
       exact Shared.pieces_spec s2ph 22 (by decide)
     · change (vc2ml >>> (5376*22))%2^5376=V2ml_22
       exact Shared.pieces_spec s2ml 22 (by decide)
     · change (vc2mh >>> (5376*22))%2^5376=V2mh_22
       exact Shared.pieces_spec s2mh 22 (by decide)
   · cases d
     · change (vc3pl >>> (5376*22))%2^5376=V3pl_22
       exact Shared.pieces_spec s3pl 22 (by decide)
     · change (vc3ph >>> (5376*22))%2^5376=V3ph_22
       exact Shared.pieces_spec s3ph 22 (by decide)
     · change (vc3ml >>> (5376*22))%2^5376=V3ml_22
       exact Shared.pieces_spec s3ml 22 (by decide)
     · change (vc3mh >>> (5376*22))%2^5376=V3mh_22
       exact Shared.pieces_spec s3mh 22 (by decide)
   · cases d
     · change (vc4pl >>> (5376*22))%2^5376=V4pl_22
       exact Shared.pieces_spec s4pl 22 (by decide)
     · change (vc4ph >>> (5376*22))%2^5376=V4ph_22
       exact Shared.pieces_spec s4ph 22 (by decide)
     · change (vc4ml >>> (5376*22))%2^5376=V4ml_22
       exact Shared.pieces_spec s4ml 22 (by decide)
     · change (vc4mh >>> (5376*22))%2^5376=V4mh_22
       exact Shared.pieces_spec s4mh 22 (by decide)
   · cases d
     · change (vc5pl >>> (5376*22))%2^5376=V5pl_22
       exact Shared.pieces_spec s5pl 22 (by decide)
     · change (vc5ph >>> (5376*22))%2^5376=V5ph_22
       exact Shared.pieces_spec s5ph 22 (by decide)
     · change (vc5ml >>> (5376*22))%2^5376=V5ml_22
       exact Shared.pieces_spec s5ml 22 (by decide)
     · change (vc5mh >>> (5376*22))%2^5376=V5mh_22
       exact Shared.pieces_spec s5mh 22 (by decide)
   · cases d
     · change (vc6pl >>> (5376*22))%2^5376=V6pl_22
       exact Shared.pieces_spec s6pl 22 (by decide)
     · change (vc6ph >>> (5376*22))%2^5376=V6ph_22
       exact Shared.pieces_spec s6ph 22 (by decide)
     · change (vc6ml >>> (5376*22))%2^5376=V6ml_22
       exact Shared.pieces_spec s6ml 22 (by decide)
     · change (vc6mh >>> (5376*22))%2^5376=V6mh_22
       exact Shared.pieces_spec s6mh 22 (by decide)
theorem tile22 (pp:ℕ)(hp:pp<32):Residual (32*22+pp):=blockResidual matchA matchH nnH globalPacket 22 cs22 r22 pp 32 (by omega) (by omega) (by rwa [lnr22]) lnr22 (by decide) eqr22 ok22 clo22 chi22 cseg22 realHrCap
#print axioms tile22
end A344388.EndToEnd
