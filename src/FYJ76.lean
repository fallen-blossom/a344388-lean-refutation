import FXOwner
import FYG76
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4560:boundaries 4560 packet4560=true:=by decide +kernel
abbrev pl4560 :=packetLookup 4560 packet4560
theorem pl4560OK (v:ℕ)(lo:4560≤v)(hi:v<4572):authentic v (pl4560 v):=by
  apply packet_auth 4560 _ packetOK4560 bc4560 v lo
  change v<4572
  exact hi
theorem bc4572:boundaries 4572 packet4572=true:=by decide +kernel
abbrev pl4572 :=packetLookup 4572 packet4572
theorem pl4572OK (v:ℕ)(lo:4572≤v)(hi:v<4584):authentic v (pl4572 v):=by
  apply packet_auth 4572 _ packetOK4572 bc4572 v lo
  change v<4584
  exact hi
theorem bc4584:boundaries 4584 packet4584=true:=by decide +kernel
abbrev pl4584 :=packetLookup 4584 packet4584
theorem pl4584OK (v:ℕ)(lo:4584≤v)(hi:v<4596):authentic v (pl4584 v):=by
  apply packet_auth 4584 _ packetOK4584 bc4584 v lo
  change v<4596
  exact hi
theorem bc4596:boundaries 4596 packet4596=true:=by decide +kernel
abbrev pl4596 :=packetLookup 4596 packet4596
theorem pl4596OK (v:ℕ)(lo:4596≤v)(hi:v<4608):authentic v (pl4596 v):=by
  apply packet_auth 4596 _ packetOK4596 bc4596 v lo
  change v<4608
  exact hi
def findFYJ76 (v:ℕ):Column:=(if v<4584 then (if v<4572 then pl4560 v else pl4572 v) else (if v<4596 then pl4584 v else pl4596 v))
theorem findFYJ76OK (v:ℕ)(lo:4560≤v)(hi:v<4608):authentic v (findFYJ76 v):=by
 unfold findFYJ76
 split
 · split
   · exact pl4560OK v (by omega) (by omega)
   · exact pl4572OK v (by omega) (by omega)
 · split
   · exact pl4584OK v (by omega) (by omega)
   · exact pl4596OK v (by omega) (by omega)
#print axioms findFYJ76OK
end A344388.FineRun
