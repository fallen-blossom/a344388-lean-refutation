import FXOwner
import FYG96
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4920:boundaries 4920 packet4920=true:=by decide +kernel
abbrev pl4920 :=packetLookup 4920 packet4920
theorem pl4920OK (v:ℕ)(lo:4920≤v)(hi:v<4922):authentic v (pl4920 v):=by
  apply packet_auth 4920 _ packetOK4920 bc4920 v lo
  change v<4922
  exact hi
theorem bc4922:boundaries 4922 packet4922=true:=by decide +kernel
abbrev pl4922 :=packetLookup 4922 packet4922
theorem pl4922OK (v:ℕ)(lo:4922≤v)(hi:v<4924):authentic v (pl4922 v):=by
  apply packet_auth 4922 _ packetOK4922 bc4922 v lo
  change v<4924
  exact hi
theorem bc4924:boundaries 4924 packet4924=true:=by decide +kernel
abbrev pl4924 :=packetLookup 4924 packet4924
theorem pl4924OK (v:ℕ)(lo:4924≤v)(hi:v<4926):authentic v (pl4924 v):=by
  apply packet_auth 4924 _ packetOK4924 bc4924 v lo
  change v<4926
  exact hi
def findFYJ96 (v:ℕ):Column:=(if v<4922 then pl4920 v else (if v<4924 then pl4922 v else pl4924 v))
theorem findFYJ96OK (v:ℕ)(lo:4920≤v)(hi:v<4926):authentic v (findFYJ96 v):=by
 unfold findFYJ96
 split
 · exact pl4920OK v (by omega) (by omega)
 · split
   · exact pl4922OK v (by omega) (by omega)
   · exact pl4924OK v (by omega) (by omega)
#print axioms findFYJ96OK
end A344388.FineRun
