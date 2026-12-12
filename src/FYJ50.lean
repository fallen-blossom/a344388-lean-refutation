import FXOwner
import FYG50
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc3000:boundaries 3000 packet3000=true:=by decide +kernel
abbrev pl3000 :=packetLookup 3000 packet3000
theorem pl3000OK (v:ℕ)(lo:3000≤v)(hi:v<3012):authentic v (pl3000 v):=by
  apply packet_auth 3000 _ packetOK3000 bc3000 v lo
  change v<3012
  exact hi
theorem bc3012:boundaries 3012 packet3012=true:=by decide +kernel
abbrev pl3012 :=packetLookup 3012 packet3012
theorem pl3012OK (v:ℕ)(lo:3012≤v)(hi:v<3024):authentic v (pl3012 v):=by
  apply packet_auth 3012 _ packetOK3012 bc3012 v lo
  change v<3024
  exact hi
theorem bc3024:boundaries 3024 packet3024=true:=by decide +kernel
abbrev pl3024 :=packetLookup 3024 packet3024
theorem pl3024OK (v:ℕ)(lo:3024≤v)(hi:v<3036):authentic v (pl3024 v):=by
  apply packet_auth 3024 _ packetOK3024 bc3024 v lo
  change v<3036
  exact hi
theorem bc3036:boundaries 3036 packet3036=true:=by decide +kernel
abbrev pl3036 :=packetLookup 3036 packet3036
theorem pl3036OK (v:ℕ)(lo:3036≤v)(hi:v<3048):authentic v (pl3036 v):=by
  apply packet_auth 3036 _ packetOK3036 bc3036 v lo
  change v<3048
  exact hi
theorem bc3048:boundaries 3048 packet3048=true:=by decide +kernel
abbrev pl3048 :=packetLookup 3048 packet3048
theorem pl3048OK (v:ℕ)(lo:3048≤v)(hi:v<3060):authentic v (pl3048 v):=by
  apply packet_auth 3048 _ packetOK3048 bc3048 v lo
  change v<3060
  exact hi
def findFYJ50 (v:ℕ):Column:=(if v<3024 then (if v<3012 then pl3000 v else pl3012 v) else (if v<3036 then pl3024 v else (if v<3048 then pl3036 v else pl3048 v)))
theorem findFYJ50OK (v:ℕ)(lo:3000≤v)(hi:v<3060):authentic v (findFYJ50 v):=by
 unfold findFYJ50
 split
 · split
   · exact pl3000OK v (by omega) (by omega)
   · exact pl3012OK v (by omega) (by omega)
 · split
   · exact pl3024OK v (by omega) (by omega)
   · split
     · exact pl3036OK v (by omega) (by omega)
     · exact pl3048OK v (by omega) (by omega)
#print axioms findFYJ50OK
end A344388.FineRun
