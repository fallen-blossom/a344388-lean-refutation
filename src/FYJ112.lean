import FXOwner
import FYG112
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4995:boundaries 4995 packet4995=true:=by decide +kernel
abbrev pl4995 :=packetLookup 4995 packet4995
theorem pl4995OK (v:ℕ)(lo:4995≤v)(hi:v<4996):authentic v (pl4995 v):=by
  apply packet_auth 4995 _ packetOK4995 bc4995 v lo
  change v<4996
  exact hi
theorem bc4996:boundaries 4996 packet4996=true:=by decide +kernel
abbrev pl4996 :=packetLookup 4996 packet4996
theorem pl4996OK (v:ℕ)(lo:4996≤v)(hi:v<4997):authentic v (pl4996 v):=by
  apply packet_auth 4996 _ packetOK4996 bc4996 v lo
  change v<4997
  exact hi
theorem bc4997:boundaries 4997 packet4997=true:=by decide +kernel
abbrev pl4997 :=packetLookup 4997 packet4997
theorem pl4997OK (v:ℕ)(lo:4997≤v)(hi:v<4998):authentic v (pl4997 v):=by
  apply packet_auth 4997 _ packetOK4997 bc4997 v lo
  change v<4998
  exact hi
def findFYJ112 (v:ℕ):Column:=(if v<4996 then pl4995 v else (if v<4997 then pl4996 v else pl4997 v))
theorem findFYJ112OK (v:ℕ)(lo:4995≤v)(hi:v<4998):authentic v (findFYJ112 v):=by
 unfold findFYJ112
 split
 · exact pl4995OK v (by omega) (by omega)
 · split
   · exact pl4996OK v (by omega) (by omega)
   · exact pl4997OK v (by omega) (by omega)
#print axioms findFYJ112OK
end A344388.FineRun
