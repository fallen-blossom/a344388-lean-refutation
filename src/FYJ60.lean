import FXOwner
import FYG60
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc3600:boundaries 3600 packet3600=true:=by decide +kernel
abbrev pl3600 :=packetLookup 3600 packet3600
theorem pl3600OK (v:ℕ)(lo:3600≤v)(hi:v<3612):authentic v (pl3600 v):=by
  apply packet_auth 3600 _ packetOK3600 bc3600 v lo
  change v<3612
  exact hi
theorem bc3612:boundaries 3612 packet3612=true:=by decide +kernel
abbrev pl3612 :=packetLookup 3612 packet3612
theorem pl3612OK (v:ℕ)(lo:3612≤v)(hi:v<3624):authentic v (pl3612 v):=by
  apply packet_auth 3612 _ packetOK3612 bc3612 v lo
  change v<3624
  exact hi
theorem bc3624:boundaries 3624 packet3624=true:=by decide +kernel
abbrev pl3624 :=packetLookup 3624 packet3624
theorem pl3624OK (v:ℕ)(lo:3624≤v)(hi:v<3636):authentic v (pl3624 v):=by
  apply packet_auth 3624 _ packetOK3624 bc3624 v lo
  change v<3636
  exact hi
theorem bc3636:boundaries 3636 packet3636=true:=by decide +kernel
abbrev pl3636 :=packetLookup 3636 packet3636
theorem pl3636OK (v:ℕ)(lo:3636≤v)(hi:v<3648):authentic v (pl3636 v):=by
  apply packet_auth 3636 _ packetOK3636 bc3636 v lo
  change v<3648
  exact hi
theorem bc3648:boundaries 3648 packet3648=true:=by decide +kernel
abbrev pl3648 :=packetLookup 3648 packet3648
theorem pl3648OK (v:ℕ)(lo:3648≤v)(hi:v<3660):authentic v (pl3648 v):=by
  apply packet_auth 3648 _ packetOK3648 bc3648 v lo
  change v<3660
  exact hi
def findFYJ60 (v:ℕ):Column:=(if v<3624 then (if v<3612 then pl3600 v else pl3612 v) else (if v<3636 then pl3624 v else (if v<3648 then pl3636 v else pl3648 v)))
theorem findFYJ60OK (v:ℕ)(lo:3600≤v)(hi:v<3660):authentic v (findFYJ60 v):=by
 unfold findFYJ60
 split
 · split
   · exact pl3600OK v (by omega) (by omega)
   · exact pl3612OK v (by omega) (by omega)
 · split
   · exact pl3624OK v (by omega) (by omega)
   · split
     · exact pl3636OK v (by omega) (by omega)
     · exact pl3648OK v (by omega) (by omega)
#print axioms findFYJ60OK
end A344388.FineRun
