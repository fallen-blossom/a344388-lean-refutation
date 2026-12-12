import FXOwner
import FYG91
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4879:boundaries 4879 packet4879=true:=by decide +kernel
abbrev pl4879 :=packetLookup 4879 packet4879
theorem pl4879OK (v:ℕ)(lo:4879≤v)(hi:v<4882):authentic v (pl4879 v):=by
  apply packet_auth 4879 _ packetOK4879 bc4879 v lo
  change v<4882
  exact hi
theorem bc4882:boundaries 4882 packet4882=true:=by decide +kernel
abbrev pl4882 :=packetLookup 4882 packet4882
theorem pl4882OK (v:ℕ)(lo:4882≤v)(hi:v<4885):authentic v (pl4882 v):=by
  apply packet_auth 4882 _ packetOK4882 bc4882 v lo
  change v<4885
  exact hi
theorem bc4885:boundaries 4885 packet4885=true:=by decide +kernel
abbrev pl4885 :=packetLookup 4885 packet4885
theorem pl4885OK (v:ℕ)(lo:4885≤v)(hi:v<4888):authentic v (pl4885 v):=by
  apply packet_auth 4885 _ packetOK4885 bc4885 v lo
  change v<4888
  exact hi
def findFYJ91 (v:ℕ):Column:=(if v<4882 then pl4879 v else (if v<4885 then pl4882 v else pl4885 v))
theorem findFYJ91OK (v:ℕ)(lo:4879≤v)(hi:v<4888):authentic v (findFYJ91 v):=by
 unfold findFYJ91
 split
 · exact pl4879OK v (by omega) (by omega)
 · split
   · exact pl4882OK v (by omega) (by omega)
   · exact pl4885OK v (by omega) (by omega)
#print axioms findFYJ91OK
end A344388.FineRun
