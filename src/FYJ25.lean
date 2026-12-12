import FXOwner
import FYG25
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc1500:boundaries 1500 packet1500=true:=by decide +kernel
abbrev pl1500 :=packetLookup 1500 packet1500
theorem pl1500OK (v:ℕ)(lo:1500≤v)(hi:v<1512):authentic v (pl1500 v):=by
  apply packet_auth 1500 _ packetOK1500 bc1500 v lo
  change v<1512
  exact hi
theorem bc1512:boundaries 1512 packet1512=true:=by decide +kernel
abbrev pl1512 :=packetLookup 1512 packet1512
theorem pl1512OK (v:ℕ)(lo:1512≤v)(hi:v<1524):authentic v (pl1512 v):=by
  apply packet_auth 1512 _ packetOK1512 bc1512 v lo
  change v<1524
  exact hi
theorem bc1524:boundaries 1524 packet1524=true:=by decide +kernel
abbrev pl1524 :=packetLookup 1524 packet1524
theorem pl1524OK (v:ℕ)(lo:1524≤v)(hi:v<1536):authentic v (pl1524 v):=by
  apply packet_auth 1524 _ packetOK1524 bc1524 v lo
  change v<1536
  exact hi
theorem bc1536:boundaries 1536 packet1536=true:=by decide +kernel
abbrev pl1536 :=packetLookup 1536 packet1536
theorem pl1536OK (v:ℕ)(lo:1536≤v)(hi:v<1548):authentic v (pl1536 v):=by
  apply packet_auth 1536 _ packetOK1536 bc1536 v lo
  change v<1548
  exact hi
theorem bc1548:boundaries 1548 packet1548=true:=by decide +kernel
abbrev pl1548 :=packetLookup 1548 packet1548
theorem pl1548OK (v:ℕ)(lo:1548≤v)(hi:v<1560):authentic v (pl1548 v):=by
  apply packet_auth 1548 _ packetOK1548 bc1548 v lo
  change v<1560
  exact hi
def findFYJ25 (v:ℕ):Column:=(if v<1524 then (if v<1512 then pl1500 v else pl1512 v) else (if v<1536 then pl1524 v else (if v<1548 then pl1536 v else pl1548 v)))
theorem findFYJ25OK (v:ℕ)(lo:1500≤v)(hi:v<1560):authentic v (findFYJ25 v):=by
 unfold findFYJ25
 split
 · split
   · exact pl1500OK v (by omega) (by omega)
   · exact pl1512OK v (by omega) (by omega)
 · split
   · exact pl1524OK v (by omega) (by omega)
   · split
     · exact pl1536OK v (by omega) (by omega)
     · exact pl1548OK v (by omega) (by omega)
#print axioms findFYJ25OK
end A344388.FineRun
