import FXOwner
import FYG102
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4956:boundaries 4956 packet4956=true:=by decide +kernel
abbrev pl4956 :=packetLookup 4956 packet4956
theorem pl4956OK (v:ℕ)(lo:4956≤v)(hi:v<4958):authentic v (pl4956 v):=by
  apply packet_auth 4956 _ packetOK4956 bc4956 v lo
  change v<4958
  exact hi
theorem bc4958:boundaries 4958 packet4958=true:=by decide +kernel
abbrev pl4958 :=packetLookup 4958 packet4958
theorem pl4958OK (v:ℕ)(lo:4958≤v)(hi:v<4960):authentic v (pl4958 v):=by
  apply packet_auth 4958 _ packetOK4958 bc4958 v lo
  change v<4960
  exact hi
def findFYJ102 (v:ℕ):Column:=(if v<4958 then pl4956 v else pl4958 v)
theorem findFYJ102OK (v:ℕ)(lo:4956≤v)(hi:v<4960):authentic v (findFYJ102 v):=by
 unfold findFYJ102
 split
 · exact pl4956OK v (by omega) (by omega)
 · exact pl4958OK v (by omega) (by omega)
#print axioms findFYJ102OK
end A344388.FineRun
