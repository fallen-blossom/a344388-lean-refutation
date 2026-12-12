import FXOwner
import FYG24
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc1440:boundaries 1440 packet1440=true:=by decide +kernel
abbrev pl1440 :=packetLookup 1440 packet1440
theorem pl1440OK (v:ℕ)(lo:1440≤v)(hi:v<1452):authentic v (pl1440 v):=by
  apply packet_auth 1440 _ packetOK1440 bc1440 v lo
  change v<1452
  exact hi
theorem bc1452:boundaries 1452 packet1452=true:=by decide +kernel
abbrev pl1452 :=packetLookup 1452 packet1452
theorem pl1452OK (v:ℕ)(lo:1452≤v)(hi:v<1464):authentic v (pl1452 v):=by
  apply packet_auth 1452 _ packetOK1452 bc1452 v lo
  change v<1464
  exact hi
theorem bc1464:boundaries 1464 packet1464=true:=by decide +kernel
abbrev pl1464 :=packetLookup 1464 packet1464
theorem pl1464OK (v:ℕ)(lo:1464≤v)(hi:v<1476):authentic v (pl1464 v):=by
  apply packet_auth 1464 _ packetOK1464 bc1464 v lo
  change v<1476
  exact hi
theorem bc1476:boundaries 1476 packet1476=true:=by decide +kernel
abbrev pl1476 :=packetLookup 1476 packet1476
theorem pl1476OK (v:ℕ)(lo:1476≤v)(hi:v<1488):authentic v (pl1476 v):=by
  apply packet_auth 1476 _ packetOK1476 bc1476 v lo
  change v<1488
  exact hi
theorem bc1488:boundaries 1488 packet1488=true:=by decide +kernel
abbrev pl1488 :=packetLookup 1488 packet1488
theorem pl1488OK (v:ℕ)(lo:1488≤v)(hi:v<1500):authentic v (pl1488 v):=by
  apply packet_auth 1488 _ packetOK1488 bc1488 v lo
  change v<1500
  exact hi
def findFYJ24 (v:ℕ):Column:=(if v<1464 then (if v<1452 then pl1440 v else pl1452 v) else (if v<1476 then pl1464 v else (if v<1488 then pl1476 v else pl1488 v)))
theorem findFYJ24OK (v:ℕ)(lo:1440≤v)(hi:v<1500):authentic v (findFYJ24 v):=by
 unfold findFYJ24
 split
 · split
   · exact pl1440OK v (by omega) (by omega)
   · exact pl1452OK v (by omega) (by omega)
 · split
   · exact pl1464OK v (by omega) (by omega)
   · split
     · exact pl1476OK v (by omega) (by omega)
     · exact pl1488OK v (by omega) (by omega)
#print axioms findFYJ24OK
end A344388.FineRun
