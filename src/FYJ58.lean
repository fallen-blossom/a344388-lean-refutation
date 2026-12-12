import FXOwner
import FYG58
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc3480:boundaries 3480 packet3480=true:=by decide +kernel
abbrev pl3480 :=packetLookup 3480 packet3480
theorem pl3480OK (v:ℕ)(lo:3480≤v)(hi:v<3492):authentic v (pl3480 v):=by
  apply packet_auth 3480 _ packetOK3480 bc3480 v lo
  change v<3492
  exact hi
theorem bc3492:boundaries 3492 packet3492=true:=by decide +kernel
abbrev pl3492 :=packetLookup 3492 packet3492
theorem pl3492OK (v:ℕ)(lo:3492≤v)(hi:v<3504):authentic v (pl3492 v):=by
  apply packet_auth 3492 _ packetOK3492 bc3492 v lo
  change v<3504
  exact hi
theorem bc3504:boundaries 3504 packet3504=true:=by decide +kernel
abbrev pl3504 :=packetLookup 3504 packet3504
theorem pl3504OK (v:ℕ)(lo:3504≤v)(hi:v<3516):authentic v (pl3504 v):=by
  apply packet_auth 3504 _ packetOK3504 bc3504 v lo
  change v<3516
  exact hi
theorem bc3516:boundaries 3516 packet3516=true:=by decide +kernel
abbrev pl3516 :=packetLookup 3516 packet3516
theorem pl3516OK (v:ℕ)(lo:3516≤v)(hi:v<3528):authentic v (pl3516 v):=by
  apply packet_auth 3516 _ packetOK3516 bc3516 v lo
  change v<3528
  exact hi
theorem bc3528:boundaries 3528 packet3528=true:=by decide +kernel
abbrev pl3528 :=packetLookup 3528 packet3528
theorem pl3528OK (v:ℕ)(lo:3528≤v)(hi:v<3540):authentic v (pl3528 v):=by
  apply packet_auth 3528 _ packetOK3528 bc3528 v lo
  change v<3540
  exact hi
def findFYJ58 (v:ℕ):Column:=(if v<3504 then (if v<3492 then pl3480 v else pl3492 v) else (if v<3516 then pl3504 v else (if v<3528 then pl3516 v else pl3528 v)))
theorem findFYJ58OK (v:ℕ)(lo:3480≤v)(hi:v<3540):authentic v (findFYJ58 v):=by
 unfold findFYJ58
 split
 · split
   · exact pl3480OK v (by omega) (by omega)
   · exact pl3492OK v (by omega) (by omega)
 · split
   · exact pl3504OK v (by omega) (by omega)
   · split
     · exact pl3516OK v (by omega) (by omega)
     · exact pl3528OK v (by omega) (by omega)
#print axioms findFYJ58OK
end A344388.FineRun
