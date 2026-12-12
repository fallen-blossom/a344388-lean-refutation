import FXOwner
import FYG20
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc1200:boundaries 1200 packet1200=true:=by decide +kernel
abbrev pl1200 :=packetLookup 1200 packet1200
theorem pl1200OK (v:ℕ)(lo:1200≤v)(hi:v<1212):authentic v (pl1200 v):=by
  apply packet_auth 1200 _ packetOK1200 bc1200 v lo
  change v<1212
  exact hi
theorem bc1212:boundaries 1212 packet1212=true:=by decide +kernel
abbrev pl1212 :=packetLookup 1212 packet1212
theorem pl1212OK (v:ℕ)(lo:1212≤v)(hi:v<1224):authentic v (pl1212 v):=by
  apply packet_auth 1212 _ packetOK1212 bc1212 v lo
  change v<1224
  exact hi
theorem bc1224:boundaries 1224 packet1224=true:=by decide +kernel
abbrev pl1224 :=packetLookup 1224 packet1224
theorem pl1224OK (v:ℕ)(lo:1224≤v)(hi:v<1236):authentic v (pl1224 v):=by
  apply packet_auth 1224 _ packetOK1224 bc1224 v lo
  change v<1236
  exact hi
theorem bc1236:boundaries 1236 packet1236=true:=by decide +kernel
abbrev pl1236 :=packetLookup 1236 packet1236
theorem pl1236OK (v:ℕ)(lo:1236≤v)(hi:v<1248):authentic v (pl1236 v):=by
  apply packet_auth 1236 _ packetOK1236 bc1236 v lo
  change v<1248
  exact hi
theorem bc1248:boundaries 1248 packet1248=true:=by decide +kernel
abbrev pl1248 :=packetLookup 1248 packet1248
theorem pl1248OK (v:ℕ)(lo:1248≤v)(hi:v<1260):authentic v (pl1248 v):=by
  apply packet_auth 1248 _ packetOK1248 bc1248 v lo
  change v<1260
  exact hi
def findFYJ20 (v:ℕ):Column:=(if v<1224 then (if v<1212 then pl1200 v else pl1212 v) else (if v<1236 then pl1224 v else (if v<1248 then pl1236 v else pl1248 v)))
theorem findFYJ20OK (v:ℕ)(lo:1200≤v)(hi:v<1260):authentic v (findFYJ20 v):=by
 unfold findFYJ20
 split
 · split
   · exact pl1200OK v (by omega) (by omega)
   · exact pl1212OK v (by omega) (by omega)
 · split
   · exact pl1224OK v (by omega) (by omega)
   · split
     · exact pl1236OK v (by omega) (by omega)
     · exact pl1248OK v (by omega) (by omega)
#print axioms findFYJ20OK
end A344388.FineRun
