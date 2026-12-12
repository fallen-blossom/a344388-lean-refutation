import FXOwner
import FYG104
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4964:boundaries 4964 packet4964=true:=by decide +kernel
abbrev pl4964 :=packetLookup 4964 packet4964
theorem pl4964OK (v:ℕ)(lo:4964≤v)(hi:v<4966):authentic v (pl4964 v):=by
  apply packet_auth 4964 _ packetOK4964 bc4964 v lo
  change v<4966
  exact hi
theorem bc4966:boundaries 4966 packet4966=true:=by decide +kernel
abbrev pl4966 :=packetLookup 4966 packet4966
theorem pl4966OK (v:ℕ)(lo:4966≤v)(hi:v<4968):authentic v (pl4966 v):=by
  apply packet_auth 4966 _ packetOK4966 bc4966 v lo
  change v<4968
  exact hi
def findFYJ104 (v:ℕ):Column:=(if v<4966 then pl4964 v else pl4966 v)
theorem findFYJ104OK (v:ℕ)(lo:4964≤v)(hi:v<4968):authentic v (findFYJ104 v):=by
 unfold findFYJ104
 split
 · exact pl4964OK v (by omega) (by omega)
 · exact pl4966OK v (by omega) (by omega)
#print axioms findFYJ104OK
end A344388.FineRun
