import FXOwner
import FYG22
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc1320:boundaries 1320 packet1320=true:=by decide +kernel
abbrev pl1320 :=packetLookup 1320 packet1320
theorem pl1320OK (v:ℕ)(lo:1320≤v)(hi:v<1332):authentic v (pl1320 v):=by
  apply packet_auth 1320 _ packetOK1320 bc1320 v lo
  change v<1332
  exact hi
theorem bc1332:boundaries 1332 packet1332=true:=by decide +kernel
abbrev pl1332 :=packetLookup 1332 packet1332
theorem pl1332OK (v:ℕ)(lo:1332≤v)(hi:v<1344):authentic v (pl1332 v):=by
  apply packet_auth 1332 _ packetOK1332 bc1332 v lo
  change v<1344
  exact hi
theorem bc1344:boundaries 1344 packet1344=true:=by decide +kernel
abbrev pl1344 :=packetLookup 1344 packet1344
theorem pl1344OK (v:ℕ)(lo:1344≤v)(hi:v<1356):authentic v (pl1344 v):=by
  apply packet_auth 1344 _ packetOK1344 bc1344 v lo
  change v<1356
  exact hi
theorem bc1356:boundaries 1356 packet1356=true:=by decide +kernel
abbrev pl1356 :=packetLookup 1356 packet1356
theorem pl1356OK (v:ℕ)(lo:1356≤v)(hi:v<1368):authentic v (pl1356 v):=by
  apply packet_auth 1356 _ packetOK1356 bc1356 v lo
  change v<1368
  exact hi
theorem bc1368:boundaries 1368 packet1368=true:=by decide +kernel
abbrev pl1368 :=packetLookup 1368 packet1368
theorem pl1368OK (v:ℕ)(lo:1368≤v)(hi:v<1380):authentic v (pl1368 v):=by
  apply packet_auth 1368 _ packetOK1368 bc1368 v lo
  change v<1380
  exact hi
def findFYJ22 (v:ℕ):Column:=(if v<1344 then (if v<1332 then pl1320 v else pl1332 v) else (if v<1356 then pl1344 v else (if v<1368 then pl1356 v else pl1368 v)))
theorem findFYJ22OK (v:ℕ)(lo:1320≤v)(hi:v<1380):authentic v (findFYJ22 v):=by
 unfold findFYJ22
 split
 · split
   · exact pl1320OK v (by omega) (by omega)
   · exact pl1332OK v (by omega) (by omega)
 · split
   · exact pl1344OK v (by omega) (by omega)
   · split
     · exact pl1356OK v (by omega) (by omega)
     · exact pl1368OK v (by omega) (by omega)
#print axioms findFYJ22OK
end A344388.FineRun
