import AllPackets
import FinalB8
import RealCap
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.EndToEnd
open PackedTaylor Fixed
theorem clo8 (k:Fin 7):(cs8[k.val]'(by change k.val<7;exact k.isLt)).lo=((globalPacket k .pl).ma:ℤ)-(globalPacket k .mh).ma:=by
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
theorem chi8 (k:Fin 7):(cs8[k.val]'(by change k.val<7;exact k.isLt)).hi=((globalPacket k .ph).ma:ℤ)-(globalPacket k .ml).ma:=by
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
theorem cseg8 (k:Fin 7)(d:Direction):((globalPacket k d).v >>> (dg*(32*8)))%2^(dg*32)=elemC (cs8[k.val]'(by change k.val<7;exact k.isLt)) d:=by
   rcases k with ⟨k,h⟩
   have dis:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6:=by omega
   rcases dis with h|h|h|h|h|h|h <;> subst k
   · cases d
     · change (vc0pl >>> (5376*8))%2^5376=V0pl_8
       exact Shared.pieces_spec s0pl 8 (by decide)
     · change (vc0ph >>> (5376*8))%2^5376=V0ph_8
       exact Shared.pieces_spec s0ph 8 (by decide)
     · change (vc0ml >>> (5376*8))%2^5376=V0ml_8
       exact Shared.pieces_spec s0ml 8 (by decide)
     · change (vc0mh >>> (5376*8))%2^5376=V0mh_8
       exact Shared.pieces_spec s0mh 8 (by decide)
   · cases d
     · change (vc1pl >>> (5376*8))%2^5376=V1pl_8
       exact Shared.pieces_spec s1pl 8 (by decide)
     · change (vc1ph >>> (5376*8))%2^5376=V1ph_8
       exact Shared.pieces_spec s1ph 8 (by decide)
     · change (vc1ml >>> (5376*8))%2^5376=V1ml_8
       exact Shared.pieces_spec s1ml 8 (by decide)
     · change (vc1mh >>> (5376*8))%2^5376=V1mh_8
       exact Shared.pieces_spec s1mh 8 (by decide)
   · cases d
     · change (vc2pl >>> (5376*8))%2^5376=V2pl_8
       exact Shared.pieces_spec s2pl 8 (by decide)
     · change (vc2ph >>> (5376*8))%2^5376=V2ph_8
       exact Shared.pieces_spec s2ph 8 (by decide)
     · change (vc2ml >>> (5376*8))%2^5376=V2ml_8
       exact Shared.pieces_spec s2ml 8 (by decide)
     · change (vc2mh >>> (5376*8))%2^5376=V2mh_8
       exact Shared.pieces_spec s2mh 8 (by decide)
   · cases d
     · change (vc3pl >>> (5376*8))%2^5376=V3pl_8
       exact Shared.pieces_spec s3pl 8 (by decide)
     · change (vc3ph >>> (5376*8))%2^5376=V3ph_8
       exact Shared.pieces_spec s3ph 8 (by decide)
     · change (vc3ml >>> (5376*8))%2^5376=V3ml_8
       exact Shared.pieces_spec s3ml 8 (by decide)
     · change (vc3mh >>> (5376*8))%2^5376=V3mh_8
       exact Shared.pieces_spec s3mh 8 (by decide)
   · cases d
     · change (vc4pl >>> (5376*8))%2^5376=V4pl_8
       exact Shared.pieces_spec s4pl 8 (by decide)
     · change (vc4ph >>> (5376*8))%2^5376=V4ph_8
       exact Shared.pieces_spec s4ph 8 (by decide)
     · change (vc4ml >>> (5376*8))%2^5376=V4ml_8
       exact Shared.pieces_spec s4ml 8 (by decide)
     · change (vc4mh >>> (5376*8))%2^5376=V4mh_8
       exact Shared.pieces_spec s4mh 8 (by decide)
   · cases d
     · change (vc5pl >>> (5376*8))%2^5376=V5pl_8
       exact Shared.pieces_spec s5pl 8 (by decide)
     · change (vc5ph >>> (5376*8))%2^5376=V5ph_8
       exact Shared.pieces_spec s5ph 8 (by decide)
     · change (vc5ml >>> (5376*8))%2^5376=V5ml_8
       exact Shared.pieces_spec s5ml 8 (by decide)
     · change (vc5mh >>> (5376*8))%2^5376=V5mh_8
       exact Shared.pieces_spec s5mh 8 (by decide)
   · cases d
     · change (vc6pl >>> (5376*8))%2^5376=V6pl_8
       exact Shared.pieces_spec s6pl 8 (by decide)
     · change (vc6ph >>> (5376*8))%2^5376=V6ph_8
       exact Shared.pieces_spec s6ph 8 (by decide)
     · change (vc6ml >>> (5376*8))%2^5376=V6ml_8
       exact Shared.pieces_spec s6ml 8 (by decide)
     · change (vc6mh >>> (5376*8))%2^5376=V6mh_8
       exact Shared.pieces_spec s6mh 8 (by decide)
theorem tile8 (pp:ℕ)(hp:pp<32):Residual (32*8+pp):=blockResidual matchA matchH nnH globalPacket 8 cs8 r8 pp 32 (by omega) (by omega) (by rwa [lnr8]) lnr8 (by decide) eqr8 ok8 clo8 chi8 cseg8 realHrCap
#print axioms tile8
end A344388.EndToEnd
