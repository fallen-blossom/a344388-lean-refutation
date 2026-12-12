import FXOwner
import FYG106
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4972:boundaries 4972 packet4972=true:=by decide +kernel
abbrev pl4972 :=packetLookup 4972 packet4972
theorem pl4972OK (v:ℕ)(lo:4972≤v)(hi:v<4974):authentic v (pl4972 v):=by
  apply packet_auth 4972 _ packetOK4972 bc4972 v lo
  change v<4974
  exact hi
theorem bc4974:boundaries 4974 packet4974=true:=by decide +kernel
abbrev pl4974 :=packetLookup 4974 packet4974
theorem pl4974OK (v:ℕ)(lo:4974≤v)(hi:v<4976):authentic v (pl4974 v):=by
  apply packet_auth 4974 _ packetOK4974 bc4974 v lo
  change v<4976
  exact hi
def findFYJ106 (v:ℕ):Column:=(if v<4974 then pl4972 v else pl4974 v)
theorem findFYJ106OK (v:ℕ)(lo:4972≤v)(hi:v<4976):authentic v (findFYJ106 v):=by
 unfold findFYJ106
 split
 · exact pl4972OK v (by omega) (by omega)
 · exact pl4974OK v (by omega) (by omega)
#print axioms findFYJ106OK
end A344388.FineRun
