import FXOwner
import FYG51
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc3060:boundaries 3060 packet3060=true:=by decide +kernel
abbrev pl3060 :=packetLookup 3060 packet3060
theorem pl3060OK (v:ℕ)(lo:3060≤v)(hi:v<3072):authentic v (pl3060 v):=by
  apply packet_auth 3060 _ packetOK3060 bc3060 v lo
  change v<3072
  exact hi
theorem bc3072:boundaries 3072 packet3072=true:=by decide +kernel
abbrev pl3072 :=packetLookup 3072 packet3072
theorem pl3072OK (v:ℕ)(lo:3072≤v)(hi:v<3084):authentic v (pl3072 v):=by
  apply packet_auth 3072 _ packetOK3072 bc3072 v lo
  change v<3084
  exact hi
theorem bc3084:boundaries 3084 packet3084=true:=by decide +kernel
abbrev pl3084 :=packetLookup 3084 packet3084
theorem pl3084OK (v:ℕ)(lo:3084≤v)(hi:v<3096):authentic v (pl3084 v):=by
  apply packet_auth 3084 _ packetOK3084 bc3084 v lo
  change v<3096
  exact hi
theorem bc3096:boundaries 3096 packet3096=true:=by decide +kernel
abbrev pl3096 :=packetLookup 3096 packet3096
theorem pl3096OK (v:ℕ)(lo:3096≤v)(hi:v<3108):authentic v (pl3096 v):=by
  apply packet_auth 3096 _ packetOK3096 bc3096 v lo
  change v<3108
  exact hi
theorem bc3108:boundaries 3108 packet3108=true:=by decide +kernel
abbrev pl3108 :=packetLookup 3108 packet3108
theorem pl3108OK (v:ℕ)(lo:3108≤v)(hi:v<3120):authentic v (pl3108 v):=by
  apply packet_auth 3108 _ packetOK3108 bc3108 v lo
  change v<3120
  exact hi
def findFYJ51 (v:ℕ):Column:=(if v<3084 then (if v<3072 then pl3060 v else pl3072 v) else (if v<3096 then pl3084 v else (if v<3108 then pl3096 v else pl3108 v)))
theorem findFYJ51OK (v:ℕ)(lo:3060≤v)(hi:v<3120):authentic v (findFYJ51 v):=by
 unfold findFYJ51
 split
 · split
   · exact pl3060OK v (by omega) (by omega)
   · exact pl3072OK v (by omega) (by omega)
 · split
   · exact pl3084OK v (by omega) (by omega)
   · split
     · exact pl3096OK v (by omega) (by omega)
     · exact pl3108OK v (by omega) (by omega)
#print axioms findFYJ51OK
end A344388.FineRun
