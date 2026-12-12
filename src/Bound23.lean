import AllPackets
import FinalB23
import RealCap
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.EndToEnd
open PackedTaylor Fixed
theorem clo23 (k:Fin 7):(cs23[k.val]'(by change k.val<7;exact k.isLt)).lo=((globalPacket k .pl).ma:ℤ)-(globalPacket k .mh).ma:=by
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
theorem chi23 (k:Fin 7):(cs23[k.val]'(by change k.val<7;exact k.isLt)).hi=((globalPacket k .ph).ma:ℤ)-(globalPacket k .ml).ma:=by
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
theorem cseg23 (k:Fin 7)(d:Direction):((globalPacket k d).v >>> (dg*(32*23)))%2^(dg*32)=elemC (cs23[k.val]'(by change k.val<7;exact k.isLt)) d:=by
   rcases k with ⟨k,h⟩
   have dis:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6:=by omega
   rcases dis with h|h|h|h|h|h|h <;> subst k
   · cases d
     · change (vc0pl >>> (5376*23))%2^5376=V0pl_23
       exact Shared.pieces_spec s0pl 23 (by decide)
     · change (vc0ph >>> (5376*23))%2^5376=V0ph_23
       exact Shared.pieces_spec s0ph 23 (by decide)
     · change (vc0ml >>> (5376*23))%2^5376=V0ml_23
       exact Shared.pieces_spec s0ml 23 (by decide)
     · change (vc0mh >>> (5376*23))%2^5376=V0mh_23
       exact Shared.pieces_spec s0mh 23 (by decide)
   · cases d
     · change (vc1pl >>> (5376*23))%2^5376=V1pl_23
       exact Shared.pieces_spec s1pl 23 (by decide)
     · change (vc1ph >>> (5376*23))%2^5376=V1ph_23
       exact Shared.pieces_spec s1ph 23 (by decide)
     · change (vc1ml >>> (5376*23))%2^5376=V1ml_23
       exact Shared.pieces_spec s1ml 23 (by decide)
     · change (vc1mh >>> (5376*23))%2^5376=V1mh_23
       exact Shared.pieces_spec s1mh 23 (by decide)
   · cases d
     · change (vc2pl >>> (5376*23))%2^5376=V2pl_23
       exact Shared.pieces_spec s2pl 23 (by decide)
     · change (vc2ph >>> (5376*23))%2^5376=V2ph_23
       exact Shared.pieces_spec s2ph 23 (by decide)
     · change (vc2ml >>> (5376*23))%2^5376=V2ml_23
       exact Shared.pieces_spec s2ml 23 (by decide)
     · change (vc2mh >>> (5376*23))%2^5376=V2mh_23
       exact Shared.pieces_spec s2mh 23 (by decide)
   · cases d
     · change (vc3pl >>> (5376*23))%2^5376=V3pl_23
       exact Shared.pieces_spec s3pl 23 (by decide)
     · change (vc3ph >>> (5376*23))%2^5376=V3ph_23
       exact Shared.pieces_spec s3ph 23 (by decide)
     · change (vc3ml >>> (5376*23))%2^5376=V3ml_23
       exact Shared.pieces_spec s3ml 23 (by decide)
     · change (vc3mh >>> (5376*23))%2^5376=V3mh_23
       exact Shared.pieces_spec s3mh 23 (by decide)
   · cases d
     · change (vc4pl >>> (5376*23))%2^5376=V4pl_23
       exact Shared.pieces_spec s4pl 23 (by decide)
     · change (vc4ph >>> (5376*23))%2^5376=V4ph_23
       exact Shared.pieces_spec s4ph 23 (by decide)
     · change (vc4ml >>> (5376*23))%2^5376=V4ml_23
       exact Shared.pieces_spec s4ml 23 (by decide)
     · change (vc4mh >>> (5376*23))%2^5376=V4mh_23
       exact Shared.pieces_spec s4mh 23 (by decide)
   · cases d
     · change (vc5pl >>> (5376*23))%2^5376=V5pl_23
       exact Shared.pieces_spec s5pl 23 (by decide)
     · change (vc5ph >>> (5376*23))%2^5376=V5ph_23
       exact Shared.pieces_spec s5ph 23 (by decide)
     · change (vc5ml >>> (5376*23))%2^5376=V5ml_23
       exact Shared.pieces_spec s5ml 23 (by decide)
     · change (vc5mh >>> (5376*23))%2^5376=V5mh_23
       exact Shared.pieces_spec s5mh 23 (by decide)
   · cases d
     · change (vc6pl >>> (5376*23))%2^5376=V6pl_23
       exact Shared.pieces_spec s6pl 23 (by decide)
     · change (vc6ph >>> (5376*23))%2^5376=V6ph_23
       exact Shared.pieces_spec s6ph 23 (by decide)
     · change (vc6ml >>> (5376*23))%2^5376=V6ml_23
       exact Shared.pieces_spec s6ml 23 (by decide)
     · change (vc6mh >>> (5376*23))%2^5376=V6mh_23
       exact Shared.pieces_spec s6mh 23 (by decide)
theorem tile23 (pp:ℕ)(hp:pp<32):Residual (32*23+pp):=blockResidual matchA matchH nnH globalPacket 23 cs23 r23 pp 32 (by omega) (by omega) (by rwa [lnr23]) lnr23 (by decide) eqr23 ok23 clo23 chi23 cseg23 realHrCap
#print axioms tile23
end A344388.EndToEnd
