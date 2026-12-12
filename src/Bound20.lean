import AllPackets
import FinalB20
import RealCap
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.EndToEnd
open PackedTaylor Fixed
theorem clo20 (k:Fin 7):(cs20[k.val]'(by change k.val<7;exact k.isLt)).lo=((globalPacket k .pl).ma:ℤ)-(globalPacket k .mh).ma:=by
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
theorem chi20 (k:Fin 7):(cs20[k.val]'(by change k.val<7;exact k.isLt)).hi=((globalPacket k .ph).ma:ℤ)-(globalPacket k .ml).ma:=by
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
theorem cseg20 (k:Fin 7)(d:Direction):((globalPacket k d).v >>> (dg*(32*20)))%2^(dg*32)=elemC (cs20[k.val]'(by change k.val<7;exact k.isLt)) d:=by
   rcases k with ⟨k,h⟩
   have dis:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6:=by omega
   rcases dis with h|h|h|h|h|h|h <;> subst k
   · cases d
     · change (vc0pl >>> (5376*20))%2^5376=V0pl_20
       exact Shared.pieces_spec s0pl 20 (by decide)
     · change (vc0ph >>> (5376*20))%2^5376=V0ph_20
       exact Shared.pieces_spec s0ph 20 (by decide)
     · change (vc0ml >>> (5376*20))%2^5376=V0ml_20
       exact Shared.pieces_spec s0ml 20 (by decide)
     · change (vc0mh >>> (5376*20))%2^5376=V0mh_20
       exact Shared.pieces_spec s0mh 20 (by decide)
   · cases d
     · change (vc1pl >>> (5376*20))%2^5376=V1pl_20
       exact Shared.pieces_spec s1pl 20 (by decide)
     · change (vc1ph >>> (5376*20))%2^5376=V1ph_20
       exact Shared.pieces_spec s1ph 20 (by decide)
     · change (vc1ml >>> (5376*20))%2^5376=V1ml_20
       exact Shared.pieces_spec s1ml 20 (by decide)
     · change (vc1mh >>> (5376*20))%2^5376=V1mh_20
       exact Shared.pieces_spec s1mh 20 (by decide)
   · cases d
     · change (vc2pl >>> (5376*20))%2^5376=V2pl_20
       exact Shared.pieces_spec s2pl 20 (by decide)
     · change (vc2ph >>> (5376*20))%2^5376=V2ph_20
       exact Shared.pieces_spec s2ph 20 (by decide)
     · change (vc2ml >>> (5376*20))%2^5376=V2ml_20
       exact Shared.pieces_spec s2ml 20 (by decide)
     · change (vc2mh >>> (5376*20))%2^5376=V2mh_20
       exact Shared.pieces_spec s2mh 20 (by decide)
   · cases d
     · change (vc3pl >>> (5376*20))%2^5376=V3pl_20
       exact Shared.pieces_spec s3pl 20 (by decide)
     · change (vc3ph >>> (5376*20))%2^5376=V3ph_20
       exact Shared.pieces_spec s3ph 20 (by decide)
     · change (vc3ml >>> (5376*20))%2^5376=V3ml_20
       exact Shared.pieces_spec s3ml 20 (by decide)
     · change (vc3mh >>> (5376*20))%2^5376=V3mh_20
       exact Shared.pieces_spec s3mh 20 (by decide)
   · cases d
     · change (vc4pl >>> (5376*20))%2^5376=V4pl_20
       exact Shared.pieces_spec s4pl 20 (by decide)
     · change (vc4ph >>> (5376*20))%2^5376=V4ph_20
       exact Shared.pieces_spec s4ph 20 (by decide)
     · change (vc4ml >>> (5376*20))%2^5376=V4ml_20
       exact Shared.pieces_spec s4ml 20 (by decide)
     · change (vc4mh >>> (5376*20))%2^5376=V4mh_20
       exact Shared.pieces_spec s4mh 20 (by decide)
   · cases d
     · change (vc5pl >>> (5376*20))%2^5376=V5pl_20
       exact Shared.pieces_spec s5pl 20 (by decide)
     · change (vc5ph >>> (5376*20))%2^5376=V5ph_20
       exact Shared.pieces_spec s5ph 20 (by decide)
     · change (vc5ml >>> (5376*20))%2^5376=V5ml_20
       exact Shared.pieces_spec s5ml 20 (by decide)
     · change (vc5mh >>> (5376*20))%2^5376=V5mh_20
       exact Shared.pieces_spec s5mh 20 (by decide)
   · cases d
     · change (vc6pl >>> (5376*20))%2^5376=V6pl_20
       exact Shared.pieces_spec s6pl 20 (by decide)
     · change (vc6ph >>> (5376*20))%2^5376=V6ph_20
       exact Shared.pieces_spec s6ph 20 (by decide)
     · change (vc6ml >>> (5376*20))%2^5376=V6ml_20
       exact Shared.pieces_spec s6ml 20 (by decide)
     · change (vc6mh >>> (5376*20))%2^5376=V6mh_20
       exact Shared.pieces_spec s6mh 20 (by decide)
theorem tile20 (pp:ℕ)(hp:pp<32):Residual (32*20+pp):=blockResidual matchA matchH nnH globalPacket 20 cs20 r20 pp 32 (by omega) (by omega) (by rwa [lnr20]) lnr20 (by decide) eqr20 ok20 clo20 chi20 cseg20 realHrCap
#print axioms tile20
end A344388.EndToEnd
