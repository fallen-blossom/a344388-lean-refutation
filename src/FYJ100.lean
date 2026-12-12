import FXOwner
import FYG100
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4944:boundaries 4944 packet4944=true:=by decide +kernel
abbrev pl4944 :=packetLookup 4944 packet4944
theorem pl4944OK (v:ℕ)(lo:4944≤v)(hi:v<4946):authentic v (pl4944 v):=by
  apply packet_auth 4944 _ packetOK4944 bc4944 v lo
  change v<4946
  exact hi
theorem bc4946:boundaries 4946 packet4946=true:=by decide +kernel
abbrev pl4946 :=packetLookup 4946 packet4946
theorem pl4946OK (v:ℕ)(lo:4946≤v)(hi:v<4948):authentic v (pl4946 v):=by
  apply packet_auth 4946 _ packetOK4946 bc4946 v lo
  change v<4948
  exact hi
theorem bc4948:boundaries 4948 packet4948=true:=by decide +kernel
abbrev pl4948 :=packetLookup 4948 packet4948
theorem pl4948OK (v:ℕ)(lo:4948≤v)(hi:v<4950):authentic v (pl4948 v):=by
  apply packet_auth 4948 _ packetOK4948 bc4948 v lo
  change v<4950
  exact hi
def findFYJ100 (v:ℕ):Column:=(if v<4946 then pl4944 v else (if v<4948 then pl4946 v else pl4948 v))
theorem findFYJ100OK (v:ℕ)(lo:4944≤v)(hi:v<4950):authentic v (findFYJ100 v):=by
 unfold findFYJ100
 split
 · exact pl4944OK v (by omega) (by omega)
 · split
   · exact pl4946OK v (by omega) (by omega)
   · exact pl4948OK v (by omega) (by omega)
#print axioms findFYJ100OK
end A344388.FineRun
