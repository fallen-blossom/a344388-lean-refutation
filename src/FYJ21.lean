import FXOwner
import FYG21
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc1260:boundaries 1260 packet1260=true:=by decide +kernel
abbrev pl1260 :=packetLookup 1260 packet1260
theorem pl1260OK (v:ℕ)(lo:1260≤v)(hi:v<1272):authentic v (pl1260 v):=by
  apply packet_auth 1260 _ packetOK1260 bc1260 v lo
  change v<1272
  exact hi
theorem bc1272:boundaries 1272 packet1272=true:=by decide +kernel
abbrev pl1272 :=packetLookup 1272 packet1272
theorem pl1272OK (v:ℕ)(lo:1272≤v)(hi:v<1284):authentic v (pl1272 v):=by
  apply packet_auth 1272 _ packetOK1272 bc1272 v lo
  change v<1284
  exact hi
theorem bc1284:boundaries 1284 packet1284=true:=by decide +kernel
abbrev pl1284 :=packetLookup 1284 packet1284
theorem pl1284OK (v:ℕ)(lo:1284≤v)(hi:v<1296):authentic v (pl1284 v):=by
  apply packet_auth 1284 _ packetOK1284 bc1284 v lo
  change v<1296
  exact hi
theorem bc1296:boundaries 1296 packet1296=true:=by decide +kernel
abbrev pl1296 :=packetLookup 1296 packet1296
theorem pl1296OK (v:ℕ)(lo:1296≤v)(hi:v<1308):authentic v (pl1296 v):=by
  apply packet_auth 1296 _ packetOK1296 bc1296 v lo
  change v<1308
  exact hi
theorem bc1308:boundaries 1308 packet1308=true:=by decide +kernel
abbrev pl1308 :=packetLookup 1308 packet1308
theorem pl1308OK (v:ℕ)(lo:1308≤v)(hi:v<1320):authentic v (pl1308 v):=by
  apply packet_auth 1308 _ packetOK1308 bc1308 v lo
  change v<1320
  exact hi
def findFYJ21 (v:ℕ):Column:=(if v<1284 then (if v<1272 then pl1260 v else pl1272 v) else (if v<1296 then pl1284 v else (if v<1308 then pl1296 v else pl1308 v)))
theorem findFYJ21OK (v:ℕ)(lo:1260≤v)(hi:v<1320):authentic v (findFYJ21 v):=by
 unfold findFYJ21
 split
 · split
   · exact pl1260OK v (by omega) (by omega)
   · exact pl1272OK v (by omega) (by omega)
 · split
   · exact pl1284OK v (by omega) (by omega)
   · split
     · exact pl1296OK v (by omega) (by omega)
     · exact pl1308OK v (by omega) (by omega)
#print axioms findFYJ21OK
end A344388.FineRun
