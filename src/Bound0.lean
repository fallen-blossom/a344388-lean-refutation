import AllPackets
import FinalB0
import RealCap
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.EndToEnd
open PackedTaylor Fixed
theorem clo0 (k:Fin 7):(cs0[k.val]'(by change k.val<7;exact k.isLt)).lo=((globalPacket k .pl).ma:ℤ)-(globalPacket k .mh).ma:=by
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
theorem chi0 (k:Fin 7):(cs0[k.val]'(by change k.val<7;exact k.isLt)).hi=((globalPacket k .ph).ma:ℤ)-(globalPacket k .ml).ma:=by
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
theorem cseg0 (k:Fin 7)(d:Direction):((globalPacket k d).v >>> (dg*(32*0)))%2^(dg*32)=elemC (cs0[k.val]'(by change k.val<7;exact k.isLt)) d:=by
   rcases k with ⟨k,h⟩
   have dis:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6:=by omega
   rcases dis with h|h|h|h|h|h|h <;> subst k
   · cases d
     · change (vc0pl >>> (5376*0))%2^5376=V0pl_0
       exact Shared.pieces_spec s0pl 0 (by decide)
     · change (vc0ph >>> (5376*0))%2^5376=V0ph_0
       exact Shared.pieces_spec s0ph 0 (by decide)
     · change (vc0ml >>> (5376*0))%2^5376=V0ml_0
       exact Shared.pieces_spec s0ml 0 (by decide)
     · change (vc0mh >>> (5376*0))%2^5376=V0mh_0
       exact Shared.pieces_spec s0mh 0 (by decide)
   · cases d
     · change (vc1pl >>> (5376*0))%2^5376=V1pl_0
       exact Shared.pieces_spec s1pl 0 (by decide)
     · change (vc1ph >>> (5376*0))%2^5376=V1ph_0
       exact Shared.pieces_spec s1ph 0 (by decide)
     · change (vc1ml >>> (5376*0))%2^5376=V1ml_0
       exact Shared.pieces_spec s1ml 0 (by decide)
     · change (vc1mh >>> (5376*0))%2^5376=V1mh_0
       exact Shared.pieces_spec s1mh 0 (by decide)
   · cases d
     · change (vc2pl >>> (5376*0))%2^5376=V2pl_0
       exact Shared.pieces_spec s2pl 0 (by decide)
     · change (vc2ph >>> (5376*0))%2^5376=V2ph_0
       exact Shared.pieces_spec s2ph 0 (by decide)
     · change (vc2ml >>> (5376*0))%2^5376=V2ml_0
       exact Shared.pieces_spec s2ml 0 (by decide)
     · change (vc2mh >>> (5376*0))%2^5376=V2mh_0
       exact Shared.pieces_spec s2mh 0 (by decide)
   · cases d
     · change (vc3pl >>> (5376*0))%2^5376=V3pl_0
       exact Shared.pieces_spec s3pl 0 (by decide)
     · change (vc3ph >>> (5376*0))%2^5376=V3ph_0
       exact Shared.pieces_spec s3ph 0 (by decide)
     · change (vc3ml >>> (5376*0))%2^5376=V3ml_0
       exact Shared.pieces_spec s3ml 0 (by decide)
     · change (vc3mh >>> (5376*0))%2^5376=V3mh_0
       exact Shared.pieces_spec s3mh 0 (by decide)
   · cases d
     · change (vc4pl >>> (5376*0))%2^5376=V4pl_0
       exact Shared.pieces_spec s4pl 0 (by decide)
     · change (vc4ph >>> (5376*0))%2^5376=V4ph_0
       exact Shared.pieces_spec s4ph 0 (by decide)
     · change (vc4ml >>> (5376*0))%2^5376=V4ml_0
       exact Shared.pieces_spec s4ml 0 (by decide)
     · change (vc4mh >>> (5376*0))%2^5376=V4mh_0
       exact Shared.pieces_spec s4mh 0 (by decide)
   · cases d
     · change (vc5pl >>> (5376*0))%2^5376=V5pl_0
       exact Shared.pieces_spec s5pl 0 (by decide)
     · change (vc5ph >>> (5376*0))%2^5376=V5ph_0
       exact Shared.pieces_spec s5ph 0 (by decide)
     · change (vc5ml >>> (5376*0))%2^5376=V5ml_0
       exact Shared.pieces_spec s5ml 0 (by decide)
     · change (vc5mh >>> (5376*0))%2^5376=V5mh_0
       exact Shared.pieces_spec s5mh 0 (by decide)
   · cases d
     · change (vc6pl >>> (5376*0))%2^5376=V6pl_0
       exact Shared.pieces_spec s6pl 0 (by decide)
     · change (vc6ph >>> (5376*0))%2^5376=V6ph_0
       exact Shared.pieces_spec s6ph 0 (by decide)
     · change (vc6ml >>> (5376*0))%2^5376=V6ml_0
       exact Shared.pieces_spec s6ml 0 (by decide)
     · change (vc6mh >>> (5376*0))%2^5376=V6mh_0
       exact Shared.pieces_spec s6mh 0 (by decide)
theorem tile0 (pp:ℕ)(hp:pp<32):Residual (32*0+pp):=blockResidual matchA matchH nnH globalPacket 0 cs0 r0 pp 32 (by omega) (by omega) (by rwa [lnr0]) lnr0 (by decide) eqr0 ok0 clo0 chi0 cseg0 realHrCap
#print axioms tile0
end A344388.EndToEnd
