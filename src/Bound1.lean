import AllPackets
import FinalB1
import RealCap
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.EndToEnd
open PackedTaylor Fixed
theorem clo1 (k:Fin 7):(cs1[k.val]'(by change k.val<7;exact k.isLt)).lo=((globalPacket k .pl).ma:ℤ)-(globalPacket k .mh).ma:=by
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
theorem chi1 (k:Fin 7):(cs1[k.val]'(by change k.val<7;exact k.isLt)).hi=((globalPacket k .ph).ma:ℤ)-(globalPacket k .ml).ma:=by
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
theorem cseg1 (k:Fin 7)(d:Direction):((globalPacket k d).v >>> (dg*(32*1)))%2^(dg*32)=elemC (cs1[k.val]'(by change k.val<7;exact k.isLt)) d:=by
   rcases k with ⟨k,h⟩
   have dis:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6:=by omega
   rcases dis with h|h|h|h|h|h|h <;> subst k
   · cases d
     · change (vc0pl >>> (5376*1))%2^5376=V0pl_1
       exact Shared.pieces_spec s0pl 1 (by decide)
     · change (vc0ph >>> (5376*1))%2^5376=V0ph_1
       exact Shared.pieces_spec s0ph 1 (by decide)
     · change (vc0ml >>> (5376*1))%2^5376=V0ml_1
       exact Shared.pieces_spec s0ml 1 (by decide)
     · change (vc0mh >>> (5376*1))%2^5376=V0mh_1
       exact Shared.pieces_spec s0mh 1 (by decide)
   · cases d
     · change (vc1pl >>> (5376*1))%2^5376=V1pl_1
       exact Shared.pieces_spec s1pl 1 (by decide)
     · change (vc1ph >>> (5376*1))%2^5376=V1ph_1
       exact Shared.pieces_spec s1ph 1 (by decide)
     · change (vc1ml >>> (5376*1))%2^5376=V1ml_1
       exact Shared.pieces_spec s1ml 1 (by decide)
     · change (vc1mh >>> (5376*1))%2^5376=V1mh_1
       exact Shared.pieces_spec s1mh 1 (by decide)
   · cases d
     · change (vc2pl >>> (5376*1))%2^5376=V2pl_1
       exact Shared.pieces_spec s2pl 1 (by decide)
     · change (vc2ph >>> (5376*1))%2^5376=V2ph_1
       exact Shared.pieces_spec s2ph 1 (by decide)
     · change (vc2ml >>> (5376*1))%2^5376=V2ml_1
       exact Shared.pieces_spec s2ml 1 (by decide)
     · change (vc2mh >>> (5376*1))%2^5376=V2mh_1
       exact Shared.pieces_spec s2mh 1 (by decide)
   · cases d
     · change (vc3pl >>> (5376*1))%2^5376=V3pl_1
       exact Shared.pieces_spec s3pl 1 (by decide)
     · change (vc3ph >>> (5376*1))%2^5376=V3ph_1
       exact Shared.pieces_spec s3ph 1 (by decide)
     · change (vc3ml >>> (5376*1))%2^5376=V3ml_1
       exact Shared.pieces_spec s3ml 1 (by decide)
     · change (vc3mh >>> (5376*1))%2^5376=V3mh_1
       exact Shared.pieces_spec s3mh 1 (by decide)
   · cases d
     · change (vc4pl >>> (5376*1))%2^5376=V4pl_1
       exact Shared.pieces_spec s4pl 1 (by decide)
     · change (vc4ph >>> (5376*1))%2^5376=V4ph_1
       exact Shared.pieces_spec s4ph 1 (by decide)
     · change (vc4ml >>> (5376*1))%2^5376=V4ml_1
       exact Shared.pieces_spec s4ml 1 (by decide)
     · change (vc4mh >>> (5376*1))%2^5376=V4mh_1
       exact Shared.pieces_spec s4mh 1 (by decide)
   · cases d
     · change (vc5pl >>> (5376*1))%2^5376=V5pl_1
       exact Shared.pieces_spec s5pl 1 (by decide)
     · change (vc5ph >>> (5376*1))%2^5376=V5ph_1
       exact Shared.pieces_spec s5ph 1 (by decide)
     · change (vc5ml >>> (5376*1))%2^5376=V5ml_1
       exact Shared.pieces_spec s5ml 1 (by decide)
     · change (vc5mh >>> (5376*1))%2^5376=V5mh_1
       exact Shared.pieces_spec s5mh 1 (by decide)
   · cases d
     · change (vc6pl >>> (5376*1))%2^5376=V6pl_1
       exact Shared.pieces_spec s6pl 1 (by decide)
     · change (vc6ph >>> (5376*1))%2^5376=V6ph_1
       exact Shared.pieces_spec s6ph 1 (by decide)
     · change (vc6ml >>> (5376*1))%2^5376=V6ml_1
       exact Shared.pieces_spec s6ml 1 (by decide)
     · change (vc6mh >>> (5376*1))%2^5376=V6mh_1
       exact Shared.pieces_spec s6mh 1 (by decide)
theorem tile1 (pp:ℕ)(hp:pp<32):Residual (32*1+pp):=blockResidual matchA matchH nnH globalPacket 1 cs1 r1 pp 32 (by omega) (by omega) (by rwa [lnr1]) lnr1 (by decide) eqr1 ok1 clo1 chi1 cseg1 realHrCap
#print axioms tile1
end A344388.EndToEnd
