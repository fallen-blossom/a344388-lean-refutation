import AllPackets
import FinalB25
import RealCap
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.EndToEnd
open PackedTaylor Fixed
theorem clo25 (k:Fin 7):(cs25[k.val]'(by change k.val<7;exact k.isLt)).lo=((globalPacket k .pl).ma:ℤ)-(globalPacket k .mh).ma:=by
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
theorem chi25 (k:Fin 7):(cs25[k.val]'(by change k.val<7;exact k.isLt)).hi=((globalPacket k .ph).ma:ℤ)-(globalPacket k .ml).ma:=by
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
theorem cseg25 (k:Fin 7)(d:Direction):((globalPacket k d).v >>> (dg*(32*25)))%2^(dg*32)=elemC (cs25[k.val]'(by change k.val<7;exact k.isLt)) d:=by
   rcases k with ⟨k,h⟩
   have dis:k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6:=by omega
   rcases dis with h|h|h|h|h|h|h <;> subst k
   · cases d
     · change (vc0pl >>> (5376*25))%2^5376=V0pl_25
       exact Shared.pieces_spec s0pl 25 (by decide)
     · change (vc0ph >>> (5376*25))%2^5376=V0ph_25
       exact Shared.pieces_spec s0ph 25 (by decide)
     · change (vc0ml >>> (5376*25))%2^5376=V0ml_25
       exact Shared.pieces_spec s0ml 25 (by decide)
     · change (vc0mh >>> (5376*25))%2^5376=V0mh_25
       exact Shared.pieces_spec s0mh 25 (by decide)
   · cases d
     · change (vc1pl >>> (5376*25))%2^5376=V1pl_25
       exact Shared.pieces_spec s1pl 25 (by decide)
     · change (vc1ph >>> (5376*25))%2^5376=V1ph_25
       exact Shared.pieces_spec s1ph 25 (by decide)
     · change (vc1ml >>> (5376*25))%2^5376=V1ml_25
       exact Shared.pieces_spec s1ml 25 (by decide)
     · change (vc1mh >>> (5376*25))%2^5376=V1mh_25
       exact Shared.pieces_spec s1mh 25 (by decide)
   · cases d
     · change (vc2pl >>> (5376*25))%2^5376=V2pl_25
       exact Shared.pieces_spec s2pl 25 (by decide)
     · change (vc2ph >>> (5376*25))%2^5376=V2ph_25
       exact Shared.pieces_spec s2ph 25 (by decide)
     · change (vc2ml >>> (5376*25))%2^5376=V2ml_25
       exact Shared.pieces_spec s2ml 25 (by decide)
     · change (vc2mh >>> (5376*25))%2^5376=V2mh_25
       exact Shared.pieces_spec s2mh 25 (by decide)
   · cases d
     · change (vc3pl >>> (5376*25))%2^5376=V3pl_25
       exact Shared.pieces_spec s3pl 25 (by decide)
     · change (vc3ph >>> (5376*25))%2^5376=V3ph_25
       exact Shared.pieces_spec s3ph 25 (by decide)
     · change (vc3ml >>> (5376*25))%2^5376=V3ml_25
       exact Shared.pieces_spec s3ml 25 (by decide)
     · change (vc3mh >>> (5376*25))%2^5376=V3mh_25
       exact Shared.pieces_spec s3mh 25 (by decide)
   · cases d
     · change (vc4pl >>> (5376*25))%2^5376=V4pl_25
       exact Shared.pieces_spec s4pl 25 (by decide)
     · change (vc4ph >>> (5376*25))%2^5376=V4ph_25
       exact Shared.pieces_spec s4ph 25 (by decide)
     · change (vc4ml >>> (5376*25))%2^5376=V4ml_25
       exact Shared.pieces_spec s4ml 25 (by decide)
     · change (vc4mh >>> (5376*25))%2^5376=V4mh_25
       exact Shared.pieces_spec s4mh 25 (by decide)
   · cases d
     · change (vc5pl >>> (5376*25))%2^5376=V5pl_25
       exact Shared.pieces_spec s5pl 25 (by decide)
     · change (vc5ph >>> (5376*25))%2^5376=V5ph_25
       exact Shared.pieces_spec s5ph 25 (by decide)
     · change (vc5ml >>> (5376*25))%2^5376=V5ml_25
       exact Shared.pieces_spec s5ml 25 (by decide)
     · change (vc5mh >>> (5376*25))%2^5376=V5mh_25
       exact Shared.pieces_spec s5mh 25 (by decide)
   · cases d
     · change (vc6pl >>> (5376*25))%2^5376=V6pl_25
       exact Shared.pieces_spec s6pl 25 (by decide)
     · change (vc6ph >>> (5376*25))%2^5376=V6ph_25
       exact Shared.pieces_spec s6ph 25 (by decide)
     · change (vc6ml >>> (5376*25))%2^5376=V6ml_25
       exact Shared.pieces_spec s6ml 25 (by decide)
     · change (vc6mh >>> (5376*25))%2^5376=V6mh_25
       exact Shared.pieces_spec s6mh 25 (by decide)
theorem tile25 (pp:ℕ)(hp:pp<18):Residual (32*25+pp):=blockResidual matchA matchH nnH globalPacket 25 cs25 r25 pp 18 (by omega) (by omega) (by rwa [lnr25]) lnr25 (by decide) eqr25 ok25 clo25 chi25 cseg25 realHrCap
#print axioms tile25
end A344388.EndToEnd
