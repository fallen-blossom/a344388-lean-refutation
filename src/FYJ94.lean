import FXOwner
import FYG94
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4906:boundaries 4906 packet4906=true:=by decide +kernel
abbrev pl4906 :=packetLookup 4906 packet4906
theorem pl4906OK (v:ℕ)(lo:4906≤v)(hi:v<4908):authentic v (pl4906 v):=by
  apply packet_auth 4906 _ packetOK4906 bc4906 v lo
  change v<4908
  exact hi
theorem bc4908:boundaries 4908 packet4908=true:=by decide +kernel
abbrev pl4908 :=packetLookup 4908 packet4908
theorem pl4908OK (v:ℕ)(lo:4908≤v)(hi:v<4910):authentic v (pl4908 v):=by
  apply packet_auth 4908 _ packetOK4908 bc4908 v lo
  change v<4910
  exact hi
theorem bc4910:boundaries 4910 packet4910=true:=by decide +kernel
abbrev pl4910 :=packetLookup 4910 packet4910
theorem pl4910OK (v:ℕ)(lo:4910≤v)(hi:v<4912):authentic v (pl4910 v):=by
  apply packet_auth 4910 _ packetOK4910 bc4910 v lo
  change v<4912
  exact hi
theorem bc4912:boundaries 4912 packet4912=true:=by decide +kernel
abbrev pl4912 :=packetLookup 4912 packet4912
theorem pl4912OK (v:ℕ)(lo:4912≤v)(hi:v<4914):authentic v (pl4912 v):=by
  apply packet_auth 4912 _ packetOK4912 bc4912 v lo
  change v<4914
  exact hi
def findFYJ94 (v:ℕ):Column:=(if v<4910 then (if v<4908 then pl4906 v else pl4908 v) else (if v<4912 then pl4910 v else pl4912 v))
theorem findFYJ94OK (v:ℕ)(lo:4906≤v)(hi:v<4914):authentic v (findFYJ94 v):=by
 unfold findFYJ94
 split
 · split
   · exact pl4906OK v (by omega) (by omega)
   · exact pl4908OK v (by omega) (by omega)
 · split
   · exact pl4910OK v (by omega) (by omega)
   · exact pl4912OK v (by omega) (by omega)
#print axioms findFYJ94OK
end A344388.FineRun
