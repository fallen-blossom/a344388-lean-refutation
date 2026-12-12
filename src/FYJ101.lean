import FXOwner
import FYG101
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4950:boundaries 4950 packet4950=true:=by decide +kernel
abbrev pl4950 :=packetLookup 4950 packet4950
theorem pl4950OK (v:ℕ)(lo:4950≤v)(hi:v<4952):authentic v (pl4950 v):=by
  apply packet_auth 4950 _ packetOK4950 bc4950 v lo
  change v<4952
  exact hi
theorem bc4952:boundaries 4952 packet4952=true:=by decide +kernel
abbrev pl4952 :=packetLookup 4952 packet4952
theorem pl4952OK (v:ℕ)(lo:4952≤v)(hi:v<4954):authentic v (pl4952 v):=by
  apply packet_auth 4952 _ packetOK4952 bc4952 v lo
  change v<4954
  exact hi
theorem bc4954:boundaries 4954 packet4954=true:=by decide +kernel
abbrev pl4954 :=packetLookup 4954 packet4954
theorem pl4954OK (v:ℕ)(lo:4954≤v)(hi:v<4956):authentic v (pl4954 v):=by
  apply packet_auth 4954 _ packetOK4954 bc4954 v lo
  change v<4956
  exact hi
def findFYJ101 (v:ℕ):Column:=(if v<4952 then pl4950 v else (if v<4954 then pl4952 v else pl4954 v))
theorem findFYJ101OK (v:ℕ)(lo:4950≤v)(hi:v<4956):authentic v (findFYJ101 v):=by
 unfold findFYJ101
 split
 · exact pl4950OK v (by omega) (by omega)
 · split
   · exact pl4952OK v (by omega) (by omega)
   · exact pl4954OK v (by omega) (by omega)
#print axioms findFYJ101OK
end A344388.FineRun
