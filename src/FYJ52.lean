import FXOwner
import FYG52
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc3120:boundaries 3120 packet3120=true:=by decide +kernel
abbrev pl3120 :=packetLookup 3120 packet3120
theorem pl3120OK (v:ℕ)(lo:3120≤v)(hi:v<3132):authentic v (pl3120 v):=by
  apply packet_auth 3120 _ packetOK3120 bc3120 v lo
  change v<3132
  exact hi
theorem bc3132:boundaries 3132 packet3132=true:=by decide +kernel
abbrev pl3132 :=packetLookup 3132 packet3132
theorem pl3132OK (v:ℕ)(lo:3132≤v)(hi:v<3144):authentic v (pl3132 v):=by
  apply packet_auth 3132 _ packetOK3132 bc3132 v lo
  change v<3144
  exact hi
theorem bc3144:boundaries 3144 packet3144=true:=by decide +kernel
abbrev pl3144 :=packetLookup 3144 packet3144
theorem pl3144OK (v:ℕ)(lo:3144≤v)(hi:v<3156):authentic v (pl3144 v):=by
  apply packet_auth 3144 _ packetOK3144 bc3144 v lo
  change v<3156
  exact hi
theorem bc3156:boundaries 3156 packet3156=true:=by decide +kernel
abbrev pl3156 :=packetLookup 3156 packet3156
theorem pl3156OK (v:ℕ)(lo:3156≤v)(hi:v<3168):authentic v (pl3156 v):=by
  apply packet_auth 3156 _ packetOK3156 bc3156 v lo
  change v<3168
  exact hi
theorem bc3168:boundaries 3168 packet3168=true:=by decide +kernel
abbrev pl3168 :=packetLookup 3168 packet3168
theorem pl3168OK (v:ℕ)(lo:3168≤v)(hi:v<3180):authentic v (pl3168 v):=by
  apply packet_auth 3168 _ packetOK3168 bc3168 v lo
  change v<3180
  exact hi
def findFYJ52 (v:ℕ):Column:=(if v<3144 then (if v<3132 then pl3120 v else pl3132 v) else (if v<3156 then pl3144 v else (if v<3168 then pl3156 v else pl3168 v)))
theorem findFYJ52OK (v:ℕ)(lo:3120≤v)(hi:v<3180):authentic v (findFYJ52 v):=by
 unfold findFYJ52
 split
 · split
   · exact pl3120OK v (by omega) (by omega)
   · exact pl3132OK v (by omega) (by omega)
 · split
   · exact pl3144OK v (by omega) (by omega)
   · split
     · exact pl3156OK v (by omega) (by omega)
     · exact pl3168OK v (by omega) (by omega)
#print axioms findFYJ52OK
end A344388.FineRun
