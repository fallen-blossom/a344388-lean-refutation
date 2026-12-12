import FXOwner
import FYG107
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4976:boundaries 4976 packet4976=true:=by decide +kernel
abbrev pl4976 :=packetLookup 4976 packet4976
theorem pl4976OK (v:ℕ)(lo:4976≤v)(hi:v<4978):authentic v (pl4976 v):=by
  apply packet_auth 4976 _ packetOK4976 bc4976 v lo
  change v<4978
  exact hi
theorem bc4978:boundaries 4978 packet4978=true:=by decide +kernel
abbrev pl4978 :=packetLookup 4978 packet4978
theorem pl4978OK (v:ℕ)(lo:4978≤v)(hi:v<4980):authentic v (pl4978 v):=by
  apply packet_auth 4978 _ packetOK4978 bc4978 v lo
  change v<4980
  exact hi
def findFYJ107 (v:ℕ):Column:=(if v<4978 then pl4976 v else pl4978 v)
theorem findFYJ107OK (v:ℕ)(lo:4976≤v)(hi:v<4980):authentic v (findFYJ107 v):=by
 unfold findFYJ107
 split
 · exact pl4976OK v (by omega) (by omega)
 · exact pl4978OK v (by omega) (by omega)
#print axioms findFYJ107OK
end A344388.FineRun
