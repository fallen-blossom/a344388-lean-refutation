import AllPackets
import FinalB13
import RealCap
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.EndToEnd
open PackedTaylor Fixed
theorem clo13 (k:Fin 7):(cs13[k.val]'(by change k.val<7;exact k.isLt)).lo=((globalPacket k .pl).ma:ℤ)-(globalPacket k .mh).ma:=by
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
theorem chi13 (k:Fin 7):(cs13[k.val]'(by change k.val<7;exact k.isLt)).hi=((globalPacket k .ph).ma:ℤ)-(globalPacket k .ml).ma:=by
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
theorem cseg13 (k:Fin 7)(d:Direction):((globalPacket k d).v >>> (dg*(32*13)))%2^(dg*32)=elemC (cs13[k.val]'(by change k.val<7;exact k.isLt)) d:=by
   rcases k with ⟨k,h⟩
   have dis:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6:=by omega
   rcases dis with h|h|h|h|h|h|h <;> subst k
   · cases d
     · change (vc0pl >>> (5376*13))%2^5376=V0pl_13
       exact Shared.pieces_spec s0pl 13 (by decide)
     · change (vc0ph >>> (5376*13))%2^5376=V0ph_13
       exact Shared.pieces_spec s0ph 13 (by decide)
     · change (vc0ml >>> (5376*13))%2^5376=V0ml_13
       exact Shared.pieces_spec s0ml 13 (by decide)
     · change (vc0mh >>> (5376*13))%2^5376=V0mh_13
       exact Shared.pieces_spec s0mh 13 (by decide)
   · cases d
     · change (vc1pl >>> (5376*13))%2^5376=V1pl_13
       exact Shared.pieces_spec s1pl 13 (by decide)
     · change (vc1ph >>> (5376*13))%2^5376=V1ph_13
       exact Shared.pieces_spec s1ph 13 (by decide)
     · change (vc1ml >>> (5376*13))%2^5376=V1ml_13
       exact Shared.pieces_spec s1ml 13 (by decide)
     · change (vc1mh >>> (5376*13))%2^5376=V1mh_13
       exact Shared.pieces_spec s1mh 13 (by decide)
   · cases d
     · change (vc2pl >>> (5376*13))%2^5376=V2pl_13
       exact Shared.pieces_spec s2pl 13 (by decide)
     · change (vc2ph >>> (5376*13))%2^5376=V2ph_13
       exact Shared.pieces_spec s2ph 13 (by decide)
     · change (vc2ml >>> (5376*13))%2^5376=V2ml_13
       exact Shared.pieces_spec s2ml 13 (by decide)
     · change (vc2mh >>> (5376*13))%2^5376=V2mh_13
       exact Shared.pieces_spec s2mh 13 (by decide)
   · cases d
     · change (vc3pl >>> (5376*13))%2^5376=V3pl_13
       exact Shared.pieces_spec s3pl 13 (by decide)
     · change (vc3ph >>> (5376*13))%2^5376=V3ph_13
       exact Shared.pieces_spec s3ph 13 (by decide)
     · change (vc3ml >>> (5376*13))%2^5376=V3ml_13
       exact Shared.pieces_spec s3ml 13 (by decide)
     · change (vc3mh >>> (5376*13))%2^5376=V3mh_13
       exact Shared.pieces_spec s3mh 13 (by decide)
   · cases d
     · change (vc4pl >>> (5376*13))%2^5376=V4pl_13
       exact Shared.pieces_spec s4pl 13 (by decide)
     · change (vc4ph >>> (5376*13))%2^5376=V4ph_13
       exact Shared.pieces_spec s4ph 13 (by decide)
     · change (vc4ml >>> (5376*13))%2^5376=V4ml_13
       exact Shared.pieces_spec s4ml 13 (by decide)
     · change (vc4mh >>> (5376*13))%2^5376=V4mh_13
       exact Shared.pieces_spec s4mh 13 (by decide)
   · cases d
     · change (vc5pl >>> (5376*13))%2^5376=V5pl_13
       exact Shared.pieces_spec s5pl 13 (by decide)
     · change (vc5ph >>> (5376*13))%2^5376=V5ph_13
       exact Shared.pieces_spec s5ph 13 (by decide)
     · change (vc5ml >>> (5376*13))%2^5376=V5ml_13
       exact Shared.pieces_spec s5ml 13 (by decide)
     · change (vc5mh >>> (5376*13))%2^5376=V5mh_13
       exact Shared.pieces_spec s5mh 13 (by decide)
   · cases d
     · change (vc6pl >>> (5376*13))%2^5376=V6pl_13
       exact Shared.pieces_spec s6pl 13 (by decide)
     · change (vc6ph >>> (5376*13))%2^5376=V6ph_13
       exact Shared.pieces_spec s6ph 13 (by decide)
     · change (vc6ml >>> (5376*13))%2^5376=V6ml_13
       exact Shared.pieces_spec s6ml 13 (by decide)
     · change (vc6mh >>> (5376*13))%2^5376=V6mh_13
       exact Shared.pieces_spec s6mh 13 (by decide)
theorem tile13 (pp:ℕ)(hp:pp<32):Residual (32*13+pp):=blockResidual matchA matchH nnH globalPacket 13 cs13 r13 pp 32 (by omega) (by omega) (by rwa [lnr13]) lnr13 (by decide) eqr13 ok13 clo13 chi13 cseg13 realHrCap
#print axioms tile13
end A344388.EndToEnd
