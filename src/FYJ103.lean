import FXOwner
import FYG103
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4960:boundaries 4960 packet4960=true:=by decide +kernel
abbrev pl4960 :=packetLookup 4960 packet4960
theorem pl4960OK (v:ℕ)(lo:4960≤v)(hi:v<4962):authentic v (pl4960 v):=by
  apply packet_auth 4960 _ packetOK4960 bc4960 v lo
  change v<4962
  exact hi
theorem bc4962:boundaries 4962 packet4962=true:=by decide +kernel
abbrev pl4962 :=packetLookup 4962 packet4962
theorem pl4962OK (v:ℕ)(lo:4962≤v)(hi:v<4964):authentic v (pl4962 v):=by
  apply packet_auth 4962 _ packetOK4962 bc4962 v lo
  change v<4964
  exact hi
def findFYJ103 (v:ℕ):Column:=(if v<4962 then pl4960 v else pl4962 v)
theorem findFYJ103OK (v:ℕ)(lo:4960≤v)(hi:v<4964):authentic v (findFYJ103 v):=by
 unfold findFYJ103
 split
 · exact pl4960OK v (by omega) (by omega)
 · exact pl4962OK v (by omega) (by omega)
#print axioms findFYJ103OK
end A344388.FineRun
