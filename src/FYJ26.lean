import FXOwner
import FYG26
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc1560:boundaries 1560 packet1560=true:=by decide +kernel
abbrev pl1560 :=packetLookup 1560 packet1560
theorem pl1560OK (v:ℕ)(lo:1560≤v)(hi:v<1572):authentic v (pl1560 v):=by
  apply packet_auth 1560 _ packetOK1560 bc1560 v lo
  change v<1572
  exact hi
theorem bc1572:boundaries 1572 packet1572=true:=by decide +kernel
abbrev pl1572 :=packetLookup 1572 packet1572
theorem pl1572OK (v:ℕ)(lo:1572≤v)(hi:v<1584):authentic v (pl1572 v):=by
  apply packet_auth 1572 _ packetOK1572 bc1572 v lo
  change v<1584
  exact hi
theorem bc1584:boundaries 1584 packet1584=true:=by decide +kernel
abbrev pl1584 :=packetLookup 1584 packet1584
theorem pl1584OK (v:ℕ)(lo:1584≤v)(hi:v<1596):authentic v (pl1584 v):=by
  apply packet_auth 1584 _ packetOK1584 bc1584 v lo
  change v<1596
  exact hi
theorem bc1596:boundaries 1596 packet1596=true:=by decide +kernel
abbrev pl1596 :=packetLookup 1596 packet1596
theorem pl1596OK (v:ℕ)(lo:1596≤v)(hi:v<1608):authentic v (pl1596 v):=by
  apply packet_auth 1596 _ packetOK1596 bc1596 v lo
  change v<1608
  exact hi
theorem bc1608:boundaries 1608 packet1608=true:=by decide +kernel
abbrev pl1608 :=packetLookup 1608 packet1608
theorem pl1608OK (v:ℕ)(lo:1608≤v)(hi:v<1620):authentic v (pl1608 v):=by
  apply packet_auth 1608 _ packetOK1608 bc1608 v lo
  change v<1620
  exact hi
def findFYJ26 (v:ℕ):Column:=(if v<1584 then (if v<1572 then pl1560 v else pl1572 v) else (if v<1596 then pl1584 v else (if v<1608 then pl1596 v else pl1608 v)))
theorem findFYJ26OK (v:ℕ)(lo:1560≤v)(hi:v<1620):authentic v (findFYJ26 v):=by
 unfold findFYJ26
 split
 · split
   · exact pl1560OK v (by omega) (by omega)
   · exact pl1572OK v (by omega) (by omega)
 · split
   · exact pl1584OK v (by omega) (by omega)
   · split
     · exact pl1596OK v (by omega) (by omega)
     · exact pl1608OK v (by omega) (by omega)
#print axioms findFYJ26OK
end A344388.FineRun
