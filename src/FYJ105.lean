import FXOwner
import FYG105
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4968:boundaries 4968 packet4968=true:=by decide +kernel
abbrev pl4968 :=packetLookup 4968 packet4968
theorem pl4968OK (v:ℕ)(lo:4968≤v)(hi:v<4970):authentic v (pl4968 v):=by
  apply packet_auth 4968 _ packetOK4968 bc4968 v lo
  change v<4970
  exact hi
theorem bc4970:boundaries 4970 packet4970=true:=by decide +kernel
abbrev pl4970 :=packetLookup 4970 packet4970
theorem pl4970OK (v:ℕ)(lo:4970≤v)(hi:v<4972):authentic v (pl4970 v):=by
  apply packet_auth 4970 _ packetOK4970 bc4970 v lo
  change v<4972
  exact hi
def findFYJ105 (v:ℕ):Column:=(if v<4970 then pl4968 v else pl4970 v)
theorem findFYJ105OK (v:ℕ)(lo:4968≤v)(hi:v<4972):authentic v (findFYJ105 v):=by
 unfold findFYJ105
 split
 · exact pl4968OK v (by omega) (by omega)
 · exact pl4970OK v (by omega) (by omega)
#print axioms findFYJ105OK
end A344388.FineRun
