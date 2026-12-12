import FXOwner
import FYG57
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc3420:boundaries 3420 packet3420=true:=by decide +kernel
abbrev pl3420 :=packetLookup 3420 packet3420
theorem pl3420OK (v:ℕ)(lo:3420≤v)(hi:v<3432):authentic v (pl3420 v):=by
  apply packet_auth 3420 _ packetOK3420 bc3420 v lo
  change v<3432
  exact hi
theorem bc3432:boundaries 3432 packet3432=true:=by decide +kernel
abbrev pl3432 :=packetLookup 3432 packet3432
theorem pl3432OK (v:ℕ)(lo:3432≤v)(hi:v<3444):authentic v (pl3432 v):=by
  apply packet_auth 3432 _ packetOK3432 bc3432 v lo
  change v<3444
  exact hi
theorem bc3444:boundaries 3444 packet3444=true:=by decide +kernel
abbrev pl3444 :=packetLookup 3444 packet3444
theorem pl3444OK (v:ℕ)(lo:3444≤v)(hi:v<3456):authentic v (pl3444 v):=by
  apply packet_auth 3444 _ packetOK3444 bc3444 v lo
  change v<3456
  exact hi
theorem bc3456:boundaries 3456 packet3456=true:=by decide +kernel
abbrev pl3456 :=packetLookup 3456 packet3456
theorem pl3456OK (v:ℕ)(lo:3456≤v)(hi:v<3468):authentic v (pl3456 v):=by
  apply packet_auth 3456 _ packetOK3456 bc3456 v lo
  change v<3468
  exact hi
theorem bc3468:boundaries 3468 packet3468=true:=by decide +kernel
abbrev pl3468 :=packetLookup 3468 packet3468
theorem pl3468OK (v:ℕ)(lo:3468≤v)(hi:v<3480):authentic v (pl3468 v):=by
  apply packet_auth 3468 _ packetOK3468 bc3468 v lo
  change v<3480
  exact hi
def findFYJ57 (v:ℕ):Column:=(if v<3444 then (if v<3432 then pl3420 v else pl3432 v) else (if v<3456 then pl3444 v else (if v<3468 then pl3456 v else pl3468 v)))
theorem findFYJ57OK (v:ℕ)(lo:3420≤v)(hi:v<3480):authentic v (findFYJ57 v):=by
 unfold findFYJ57
 split
 · split
   · exact pl3420OK v (by omega) (by omega)
   · exact pl3432OK v (by omega) (by omega)
 · split
   · exact pl3444OK v (by omega) (by omega)
   · split
     · exact pl3456OK v (by omega) (by omega)
     · exact pl3468OK v (by omega) (by omega)
#print axioms findFYJ57OK
end A344388.FineRun
