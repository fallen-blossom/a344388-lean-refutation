import FXOwner
import FYG110
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4988:boundaries 4988 packet4988=true:=by decide +kernel
abbrev pl4988 :=packetLookup 4988 packet4988
theorem pl4988OK (v:ℕ)(lo:4988≤v)(hi:v<4989):authentic v (pl4988 v):=by
  apply packet_auth 4988 _ packetOK4988 bc4988 v lo
  change v<4989
  exact hi
theorem bc4989:boundaries 4989 packet4989=true:=by decide +kernel
abbrev pl4989 :=packetLookup 4989 packet4989
theorem pl4989OK (v:ℕ)(lo:4989≤v)(hi:v<4990):authentic v (pl4989 v):=by
  apply packet_auth 4989 _ packetOK4989 bc4989 v lo
  change v<4990
  exact hi
theorem bc4990:boundaries 4990 packet4990=true:=by decide +kernel
abbrev pl4990 :=packetLookup 4990 packet4990
theorem pl4990OK (v:ℕ)(lo:4990≤v)(hi:v<4991):authentic v (pl4990 v):=by
  apply packet_auth 4990 _ packetOK4990 bc4990 v lo
  change v<4991
  exact hi
theorem bc4991:boundaries 4991 packet4991=true:=by decide +kernel
abbrev pl4991 :=packetLookup 4991 packet4991
theorem pl4991OK (v:ℕ)(lo:4991≤v)(hi:v<4992):authentic v (pl4991 v):=by
  apply packet_auth 4991 _ packetOK4991 bc4991 v lo
  change v<4992
  exact hi
def findFYJ110 (v:ℕ):Column:=(if v<4990 then (if v<4989 then pl4988 v else pl4989 v) else (if v<4991 then pl4990 v else pl4991 v))
theorem findFYJ110OK (v:ℕ)(lo:4988≤v)(hi:v<4992):authentic v (findFYJ110 v):=by
 unfold findFYJ110
 split
 · split
   · exact pl4988OK v (by omega) (by omega)
   · exact pl4989OK v (by omega) (by omega)
 · split
   · exact pl4990OK v (by omega) (by omega)
   · exact pl4991OK v (by omega) (by omega)
#print axioms findFYJ110OK
end A344388.FineRun
