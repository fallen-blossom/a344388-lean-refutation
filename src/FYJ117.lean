import FXOwner
import FYG117
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc5012:boundaries 5012 packet5012=true:=by decide +kernel
abbrev pl5012 :=packetLookup 5012 packet5012
theorem pl5012OK (v:ℕ)(lo:5012≤v)(hi:v<5014):authentic v (pl5012 v):=by
  apply packet_auth 5012 _ packetOK5012 bc5012 v lo
  change v<5014
  exact hi
theorem bc5014:boundaries 5014 packet5014=true:=by decide +kernel
abbrev pl5014 :=packetLookup 5014 packet5014
theorem pl5014OK (v:ℕ)(lo:5014≤v)(hi:v<5016):authentic v (pl5014 v):=by
  apply packet_auth 5014 _ packetOK5014 bc5014 v lo
  change v<5016
  exact hi
def findFYJ117 (v:ℕ):Column:=(if v<5014 then pl5012 v else pl5014 v)
theorem findFYJ117OK (v:ℕ)(lo:5012≤v)(hi:v<5016):authentic v (findFYJ117 v):=by
 unfold findFYJ117
 split
 · exact pl5012OK v (by omega) (by omega)
 · exact pl5014OK v (by omega) (by omega)
#print axioms findFYJ117OK
end A344388.FineRun
