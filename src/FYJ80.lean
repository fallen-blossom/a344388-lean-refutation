import FXOwner
import FYG80
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4713:boundaries 4713 packet4713=true:=by decide +kernel
abbrev pl4713 :=packetLookup 4713 packet4713
theorem pl4713OK (v:ℕ)(lo:4713≤v)(hi:v<4721):authentic v (pl4713 v):=by
  apply packet_auth 4713 _ packetOK4713 bc4713 v lo
  change v<4721
  exact hi
theorem bc4721:boundaries 4721 packet4721=true:=by decide +kernel
abbrev pl4721 :=packetLookup 4721 packet4721
theorem pl4721OK (v:ℕ)(lo:4721≤v)(hi:v<4729):authentic v (pl4721 v):=by
  apply packet_auth 4721 _ packetOK4721 bc4721 v lo
  change v<4729
  exact hi
theorem bc4729:boundaries 4729 packet4729=true:=by decide +kernel
abbrev pl4729 :=packetLookup 4729 packet4729
theorem pl4729OK (v:ℕ)(lo:4729≤v)(hi:v<4737):authentic v (pl4729 v):=by
  apply packet_auth 4729 _ packetOK4729 bc4729 v lo
  change v<4737
  exact hi
def findFYJ80 (v:ℕ):Column:=(if v<4721 then pl4713 v else (if v<4729 then pl4721 v else pl4729 v))
theorem findFYJ80OK (v:ℕ)(lo:4713≤v)(hi:v<4737):authentic v (findFYJ80 v):=by
 unfold findFYJ80
 split
 · exact pl4713OK v (by omega) (by omega)
 · split
   · exact pl4721OK v (by omega) (by omega)
   · exact pl4729OK v (by omega) (by omega)
#print axioms findFYJ80OK
end A344388.FineRun
