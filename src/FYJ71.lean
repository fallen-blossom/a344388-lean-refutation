import FXOwner
import FYG71
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4260:boundaries 4260 packet4260=true:=by decide +kernel
abbrev pl4260 :=packetLookup 4260 packet4260
theorem pl4260OK (v:ℕ)(lo:4260≤v)(hi:v<4272):authentic v (pl4260 v):=by
  apply packet_auth 4260 _ packetOK4260 bc4260 v lo
  change v<4272
  exact hi
theorem bc4272:boundaries 4272 packet4272=true:=by decide +kernel
abbrev pl4272 :=packetLookup 4272 packet4272
theorem pl4272OK (v:ℕ)(lo:4272≤v)(hi:v<4284):authentic v (pl4272 v):=by
  apply packet_auth 4272 _ packetOK4272 bc4272 v lo
  change v<4284
  exact hi
theorem bc4284:boundaries 4284 packet4284=true:=by decide +kernel
abbrev pl4284 :=packetLookup 4284 packet4284
theorem pl4284OK (v:ℕ)(lo:4284≤v)(hi:v<4296):authentic v (pl4284 v):=by
  apply packet_auth 4284 _ packetOK4284 bc4284 v lo
  change v<4296
  exact hi
theorem bc4296:boundaries 4296 packet4296=true:=by decide +kernel
abbrev pl4296 :=packetLookup 4296 packet4296
theorem pl4296OK (v:ℕ)(lo:4296≤v)(hi:v<4308):authentic v (pl4296 v):=by
  apply packet_auth 4296 _ packetOK4296 bc4296 v lo
  change v<4308
  exact hi
theorem bc4308:boundaries 4308 packet4308=true:=by decide +kernel
abbrev pl4308 :=packetLookup 4308 packet4308
theorem pl4308OK (v:ℕ)(lo:4308≤v)(hi:v<4320):authentic v (pl4308 v):=by
  apply packet_auth 4308 _ packetOK4308 bc4308 v lo
  change v<4320
  exact hi
def findFYJ71 (v:ℕ):Column:=(if v<4284 then (if v<4272 then pl4260 v else pl4272 v) else (if v<4296 then pl4284 v else (if v<4308 then pl4296 v else pl4308 v)))
theorem findFYJ71OK (v:ℕ)(lo:4260≤v)(hi:v<4320):authentic v (findFYJ71 v):=by
 unfold findFYJ71
 split
 · split
   · exact pl4260OK v (by omega) (by omega)
   · exact pl4272OK v (by omega) (by omega)
 · split
   · exact pl4284OK v (by omega) (by omega)
   · split
     · exact pl4296OK v (by omega) (by omega)
     · exact pl4308OK v (by omega) (by omega)
#print axioms findFYJ71OK
end A344388.FineRun
