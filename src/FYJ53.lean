import FXOwner
import FYG53
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc3180:boundaries 3180 packet3180=true:=by decide +kernel
abbrev pl3180 :=packetLookup 3180 packet3180
theorem pl3180OK (v:ℕ)(lo:3180≤v)(hi:v<3192):authentic v (pl3180 v):=by
  apply packet_auth 3180 _ packetOK3180 bc3180 v lo
  change v<3192
  exact hi
theorem bc3192:boundaries 3192 packet3192=true:=by decide +kernel
abbrev pl3192 :=packetLookup 3192 packet3192
theorem pl3192OK (v:ℕ)(lo:3192≤v)(hi:v<3204):authentic v (pl3192 v):=by
  apply packet_auth 3192 _ packetOK3192 bc3192 v lo
  change v<3204
  exact hi
theorem bc3204:boundaries 3204 packet3204=true:=by decide +kernel
abbrev pl3204 :=packetLookup 3204 packet3204
theorem pl3204OK (v:ℕ)(lo:3204≤v)(hi:v<3216):authentic v (pl3204 v):=by
  apply packet_auth 3204 _ packetOK3204 bc3204 v lo
  change v<3216
  exact hi
theorem bc3216:boundaries 3216 packet3216=true:=by decide +kernel
abbrev pl3216 :=packetLookup 3216 packet3216
theorem pl3216OK (v:ℕ)(lo:3216≤v)(hi:v<3228):authentic v (pl3216 v):=by
  apply packet_auth 3216 _ packetOK3216 bc3216 v lo
  change v<3228
  exact hi
theorem bc3228:boundaries 3228 packet3228=true:=by decide +kernel
abbrev pl3228 :=packetLookup 3228 packet3228
theorem pl3228OK (v:ℕ)(lo:3228≤v)(hi:v<3240):authentic v (pl3228 v):=by
  apply packet_auth 3228 _ packetOK3228 bc3228 v lo
  change v<3240
  exact hi
def findFYJ53 (v:ℕ):Column:=(if v<3204 then (if v<3192 then pl3180 v else pl3192 v) else (if v<3216 then pl3204 v else (if v<3228 then pl3216 v else pl3228 v)))
theorem findFYJ53OK (v:ℕ)(lo:3180≤v)(hi:v<3240):authentic v (findFYJ53 v):=by
 unfold findFYJ53
 split
 · split
   · exact pl3180OK v (by omega) (by omega)
   · exact pl3192OK v (by omega) (by omega)
 · split
   · exact pl3204OK v (by omega) (by omega)
   · split
     · exact pl3216OK v (by omega) (by omega)
     · exact pl3228OK v (by omega) (by omega)
#print axioms findFYJ53OK
end A344388.FineRun
