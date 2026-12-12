import AllPackets
import FinalB17
import RealCap
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.EndToEnd
open PackedTaylor Fixed
theorem clo17 (k:Fin 7):(cs17[k.val]'(by change k.val<7;exact k.isLt)).lo=((globalPacket k .pl).ma:ℤ)-(globalPacket k .mh).ma:=by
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
theorem chi17 (k:Fin 7):(cs17[k.val]'(by change k.val<7;exact k.isLt)).hi=((globalPacket k .ph).ma:ℤ)-(globalPacket k .ml).ma:=by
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
theorem cseg17 (k:Fin 7)(d:Direction):((globalPacket k d).v >>> (dg*(32*17)))%2^(dg*32)=elemC (cs17[k.val]'(by change k.val<7;exact k.isLt)) d:=by
   rcases k with ⟨k,h⟩
   have dis:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6:=by omega
   rcases dis with h|h|h|h|h|h|h <;> subst k
   · cases d
     · change (vc0pl >>> (5376*17))%2^5376=V0pl_17
       exact Shared.pieces_spec s0pl 17 (by decide)
     · change (vc0ph >>> (5376*17))%2^5376=V0ph_17
       exact Shared.pieces_spec s0ph 17 (by decide)
     · change (vc0ml >>> (5376*17))%2^5376=V0ml_17
       exact Shared.pieces_spec s0ml 17 (by decide)
     · change (vc0mh >>> (5376*17))%2^5376=V0mh_17
       exact Shared.pieces_spec s0mh 17 (by decide)
   · cases d
     · change (vc1pl >>> (5376*17))%2^5376=V1pl_17
       exact Shared.pieces_spec s1pl 17 (by decide)
     · change (vc1ph >>> (5376*17))%2^5376=V1ph_17
       exact Shared.pieces_spec s1ph 17 (by decide)
     · change (vc1ml >>> (5376*17))%2^5376=V1ml_17
       exact Shared.pieces_spec s1ml 17 (by decide)
     · change (vc1mh >>> (5376*17))%2^5376=V1mh_17
       exact Shared.pieces_spec s1mh 17 (by decide)
   · cases d
     · change (vc2pl >>> (5376*17))%2^5376=V2pl_17
       exact Shared.pieces_spec s2pl 17 (by decide)
     · change (vc2ph >>> (5376*17))%2^5376=V2ph_17
       exact Shared.pieces_spec s2ph 17 (by decide)
     · change (vc2ml >>> (5376*17))%2^5376=V2ml_17
       exact Shared.pieces_spec s2ml 17 (by decide)
     · change (vc2mh >>> (5376*17))%2^5376=V2mh_17
       exact Shared.pieces_spec s2mh 17 (by decide)
   · cases d
     · change (vc3pl >>> (5376*17))%2^5376=V3pl_17
       exact Shared.pieces_spec s3pl 17 (by decide)
     · change (vc3ph >>> (5376*17))%2^5376=V3ph_17
       exact Shared.pieces_spec s3ph 17 (by decide)
     · change (vc3ml >>> (5376*17))%2^5376=V3ml_17
       exact Shared.pieces_spec s3ml 17 (by decide)
     · change (vc3mh >>> (5376*17))%2^5376=V3mh_17
       exact Shared.pieces_spec s3mh 17 (by decide)
   · cases d
     · change (vc4pl >>> (5376*17))%2^5376=V4pl_17
       exact Shared.pieces_spec s4pl 17 (by decide)
     · change (vc4ph >>> (5376*17))%2^5376=V4ph_17
       exact Shared.pieces_spec s4ph 17 (by decide)
     · change (vc4ml >>> (5376*17))%2^5376=V4ml_17
       exact Shared.pieces_spec s4ml 17 (by decide)
     · change (vc4mh >>> (5376*17))%2^5376=V4mh_17
       exact Shared.pieces_spec s4mh 17 (by decide)
   · cases d
     · change (vc5pl >>> (5376*17))%2^5376=V5pl_17
       exact Shared.pieces_spec s5pl 17 (by decide)
     · change (vc5ph >>> (5376*17))%2^5376=V5ph_17
       exact Shared.pieces_spec s5ph 17 (by decide)
     · change (vc5ml >>> (5376*17))%2^5376=V5ml_17
       exact Shared.pieces_spec s5ml 17 (by decide)
     · change (vc5mh >>> (5376*17))%2^5376=V5mh_17
       exact Shared.pieces_spec s5mh 17 (by decide)
   · cases d
     · change (vc6pl >>> (5376*17))%2^5376=V6pl_17
       exact Shared.pieces_spec s6pl 17 (by decide)
     · change (vc6ph >>> (5376*17))%2^5376=V6ph_17
       exact Shared.pieces_spec s6ph 17 (by decide)
     · change (vc6ml >>> (5376*17))%2^5376=V6ml_17
       exact Shared.pieces_spec s6ml 17 (by decide)
     · change (vc6mh >>> (5376*17))%2^5376=V6mh_17
       exact Shared.pieces_spec s6mh 17 (by decide)
theorem tile17 (pp:ℕ)(hp:pp<32):Residual (32*17+pp):=blockResidual matchA matchH nnH globalPacket 17 cs17 r17 pp 32 (by omega) (by omega) (by rwa [lnr17]) lnr17 (by decide) eqr17 ok17 clo17 chi17 cseg17 realHrCap
#print axioms tile17
end A344388.EndToEnd
