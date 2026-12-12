import FXOwner
import FYG72
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4320:boundaries 4320 packet4320=true:=by decide +kernel
abbrev pl4320 :=packetLookup 4320 packet4320
theorem pl4320OK (v:ℕ)(lo:4320≤v)(hi:v<4332):authentic v (pl4320 v):=by
  apply packet_auth 4320 _ packetOK4320 bc4320 v lo
  change v<4332
  exact hi
theorem bc4332:boundaries 4332 packet4332=true:=by decide +kernel
abbrev pl4332 :=packetLookup 4332 packet4332
theorem pl4332OK (v:ℕ)(lo:4332≤v)(hi:v<4344):authentic v (pl4332 v):=by
  apply packet_auth 4332 _ packetOK4332 bc4332 v lo
  change v<4344
  exact hi
theorem bc4344:boundaries 4344 packet4344=true:=by decide +kernel
abbrev pl4344 :=packetLookup 4344 packet4344
theorem pl4344OK (v:ℕ)(lo:4344≤v)(hi:v<4356):authentic v (pl4344 v):=by
  apply packet_auth 4344 _ packetOK4344 bc4344 v lo
  change v<4356
  exact hi
theorem bc4356:boundaries 4356 packet4356=true:=by decide +kernel
abbrev pl4356 :=packetLookup 4356 packet4356
theorem pl4356OK (v:ℕ)(lo:4356≤v)(hi:v<4368):authentic v (pl4356 v):=by
  apply packet_auth 4356 _ packetOK4356 bc4356 v lo
  change v<4368
  exact hi
theorem bc4368:boundaries 4368 packet4368=true:=by decide +kernel
abbrev pl4368 :=packetLookup 4368 packet4368
theorem pl4368OK (v:ℕ)(lo:4368≤v)(hi:v<4380):authentic v (pl4368 v):=by
  apply packet_auth 4368 _ packetOK4368 bc4368 v lo
  change v<4380
  exact hi
def findFYJ72 (v:ℕ):Column:=(if v<4344 then (if v<4332 then pl4320 v else pl4332 v) else (if v<4356 then pl4344 v else (if v<4368 then pl4356 v else pl4368 v)))
theorem findFYJ72OK (v:ℕ)(lo:4320≤v)(hi:v<4380):authentic v (findFYJ72 v):=by
 unfold findFYJ72
 split
 · split
   · exact pl4320OK v (by omega) (by omega)
   · exact pl4332OK v (by omega) (by omega)
 · split
   · exact pl4344OK v (by omega) (by omega)
   · split
     · exact pl4356OK v (by omega) (by omega)
     · exact pl4368OK v (by omega) (by omega)
#print axioms findFYJ72OK
end A344388.FineRun
