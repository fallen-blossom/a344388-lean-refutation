import FXOwner
import FYG54
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc3240:boundaries 3240 packet3240=true:=by decide +kernel
abbrev pl3240 :=packetLookup 3240 packet3240
theorem pl3240OK (v:ℕ)(lo:3240≤v)(hi:v<3252):authentic v (pl3240 v):=by
  apply packet_auth 3240 _ packetOK3240 bc3240 v lo
  change v<3252
  exact hi
theorem bc3252:boundaries 3252 packet3252=true:=by decide +kernel
abbrev pl3252 :=packetLookup 3252 packet3252
theorem pl3252OK (v:ℕ)(lo:3252≤v)(hi:v<3264):authentic v (pl3252 v):=by
  apply packet_auth 3252 _ packetOK3252 bc3252 v lo
  change v<3264
  exact hi
theorem bc3264:boundaries 3264 packet3264=true:=by decide +kernel
abbrev pl3264 :=packetLookup 3264 packet3264
theorem pl3264OK (v:ℕ)(lo:3264≤v)(hi:v<3276):authentic v (pl3264 v):=by
  apply packet_auth 3264 _ packetOK3264 bc3264 v lo
  change v<3276
  exact hi
theorem bc3276:boundaries 3276 packet3276=true:=by decide +kernel
abbrev pl3276 :=packetLookup 3276 packet3276
theorem pl3276OK (v:ℕ)(lo:3276≤v)(hi:v<3288):authentic v (pl3276 v):=by
  apply packet_auth 3276 _ packetOK3276 bc3276 v lo
  change v<3288
  exact hi
theorem bc3288:boundaries 3288 packet3288=true:=by decide +kernel
abbrev pl3288 :=packetLookup 3288 packet3288
theorem pl3288OK (v:ℕ)(lo:3288≤v)(hi:v<3300):authentic v (pl3288 v):=by
  apply packet_auth 3288 _ packetOK3288 bc3288 v lo
  change v<3300
  exact hi
def findFYJ54 (v:ℕ):Column:=(if v<3264 then (if v<3252 then pl3240 v else pl3252 v) else (if v<3276 then pl3264 v else (if v<3288 then pl3276 v else pl3288 v)))
theorem findFYJ54OK (v:ℕ)(lo:3240≤v)(hi:v<3300):authentic v (findFYJ54 v):=by
 unfold findFYJ54
 split
 · split
   · exact pl3240OK v (by omega) (by omega)
   · exact pl3252OK v (by omega) (by omega)
 · split
   · exact pl3264OK v (by omega) (by omega)
   · split
     · exact pl3276OK v (by omega) (by omega)
     · exact pl3288OK v (by omega) (by omega)
#print axioms findFYJ54OK
end A344388.FineRun
