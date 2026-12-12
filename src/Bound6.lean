import AllPackets
import FinalB6
import RealCap
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.EndToEnd
open PackedTaylor Fixed
theorem clo6 (k:Fin 7):(cs6[k.val]'(by change k.val<7;exact k.isLt)).lo=((globalPacket k .pl).ma:ℤ)-(globalPacket k .mh).ma:=by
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
theorem chi6 (k:Fin 7):(cs6[k.val]'(by change k.val<7;exact k.isLt)).hi=((globalPacket k .ph).ma:ℤ)-(globalPacket k .ml).ma:=by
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
theorem cseg6 (k:Fin 7)(d:Direction):((globalPacket k d).v >>> (dg*(32*6)))%2^(dg*32)=elemC (cs6[k.val]'(by change k.val<7;exact k.isLt)) d:=by
   rcases k with ⟨k,h⟩
   have dis:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6:=by omega
   rcases dis with h|h|h|h|h|h|h <;> subst k
   · cases d
     · change (vc0pl >>> (5376*6))%2^5376=V0pl_6
       exact Shared.pieces_spec s0pl 6 (by decide)
     · change (vc0ph >>> (5376*6))%2^5376=V0ph_6
       exact Shared.pieces_spec s0ph 6 (by decide)
     · change (vc0ml >>> (5376*6))%2^5376=V0ml_6
       exact Shared.pieces_spec s0ml 6 (by decide)
     · change (vc0mh >>> (5376*6))%2^5376=V0mh_6
       exact Shared.pieces_spec s0mh 6 (by decide)
   · cases d
     · change (vc1pl >>> (5376*6))%2^5376=V1pl_6
       exact Shared.pieces_spec s1pl 6 (by decide)
     · change (vc1ph >>> (5376*6))%2^5376=V1ph_6
       exact Shared.pieces_spec s1ph 6 (by decide)
     · change (vc1ml >>> (5376*6))%2^5376=V1ml_6
       exact Shared.pieces_spec s1ml 6 (by decide)
     · change (vc1mh >>> (5376*6))%2^5376=V1mh_6
       exact Shared.pieces_spec s1mh 6 (by decide)
   · cases d
     · change (vc2pl >>> (5376*6))%2^5376=V2pl_6
       exact Shared.pieces_spec s2pl 6 (by decide)
     · change (vc2ph >>> (5376*6))%2^5376=V2ph_6
       exact Shared.pieces_spec s2ph 6 (by decide)
     · change (vc2ml >>> (5376*6))%2^5376=V2ml_6
       exact Shared.pieces_spec s2ml 6 (by decide)
     · change (vc2mh >>> (5376*6))%2^5376=V2mh_6
       exact Shared.pieces_spec s2mh 6 (by decide)
   · cases d
     · change (vc3pl >>> (5376*6))%2^5376=V3pl_6
       exact Shared.pieces_spec s3pl 6 (by decide)
     · change (vc3ph >>> (5376*6))%2^5376=V3ph_6
       exact Shared.pieces_spec s3ph 6 (by decide)
     · change (vc3ml >>> (5376*6))%2^5376=V3ml_6
       exact Shared.pieces_spec s3ml 6 (by decide)
     · change (vc3mh >>> (5376*6))%2^5376=V3mh_6
       exact Shared.pieces_spec s3mh 6 (by decide)
   · cases d
     · change (vc4pl >>> (5376*6))%2^5376=V4pl_6
       exact Shared.pieces_spec s4pl 6 (by decide)
     · change (vc4ph >>> (5376*6))%2^5376=V4ph_6
       exact Shared.pieces_spec s4ph 6 (by decide)
     · change (vc4ml >>> (5376*6))%2^5376=V4ml_6
       exact Shared.pieces_spec s4ml 6 (by decide)
     · change (vc4mh >>> (5376*6))%2^5376=V4mh_6
       exact Shared.pieces_spec s4mh 6 (by decide)
   · cases d
     · change (vc5pl >>> (5376*6))%2^5376=V5pl_6
       exact Shared.pieces_spec s5pl 6 (by decide)
     · change (vc5ph >>> (5376*6))%2^5376=V5ph_6
       exact Shared.pieces_spec s5ph 6 (by decide)
     · change (vc5ml >>> (5376*6))%2^5376=V5ml_6
       exact Shared.pieces_spec s5ml 6 (by decide)
     · change (vc5mh >>> (5376*6))%2^5376=V5mh_6
       exact Shared.pieces_spec s5mh 6 (by decide)
   · cases d
     · change (vc6pl >>> (5376*6))%2^5376=V6pl_6
       exact Shared.pieces_spec s6pl 6 (by decide)
     · change (vc6ph >>> (5376*6))%2^5376=V6ph_6
       exact Shared.pieces_spec s6ph 6 (by decide)
     · change (vc6ml >>> (5376*6))%2^5376=V6ml_6
       exact Shared.pieces_spec s6ml 6 (by decide)
     · change (vc6mh >>> (5376*6))%2^5376=V6mh_6
       exact Shared.pieces_spec s6mh 6 (by decide)
theorem tile6 (pp:ℕ)(hp:pp<32):Residual (32*6+pp):=blockResidual matchA matchH nnH globalPacket 6 cs6 r6 pp 32 (by omega) (by omega) (by rwa [lnr6]) lnr6 (by decide) eqr6 ok6 clo6 chi6 cseg6 realHrCap
#print axioms tile6
end A344388.EndToEnd
