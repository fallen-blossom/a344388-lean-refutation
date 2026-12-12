import FXOwner
import FYG97
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4926:boundaries 4926 packet4926=true:=by decide +kernel
abbrev pl4926 :=packetLookup 4926 packet4926
theorem pl4926OK (v:ℕ)(lo:4926≤v)(hi:v<4928):authentic v (pl4926 v):=by
  apply packet_auth 4926 _ packetOK4926 bc4926 v lo
  change v<4928
  exact hi
theorem bc4928:boundaries 4928 packet4928=true:=by decide +kernel
abbrev pl4928 :=packetLookup 4928 packet4928
theorem pl4928OK (v:ℕ)(lo:4928≤v)(hi:v<4930):authentic v (pl4928 v):=by
  apply packet_auth 4928 _ packetOK4928 bc4928 v lo
  change v<4930
  exact hi
theorem bc4930:boundaries 4930 packet4930=true:=by decide +kernel
abbrev pl4930 :=packetLookup 4930 packet4930
theorem pl4930OK (v:ℕ)(lo:4930≤v)(hi:v<4932):authentic v (pl4930 v):=by
  apply packet_auth 4930 _ packetOK4930 bc4930 v lo
  change v<4932
  exact hi
def findFYJ97 (v:ℕ):Column:=(if v<4928 then pl4926 v else (if v<4930 then pl4928 v else pl4930 v))
theorem findFYJ97OK (v:ℕ)(lo:4926≤v)(hi:v<4932):authentic v (findFYJ97 v):=by
 unfold findFYJ97
 split
 · exact pl4926OK v (by omega) (by omega)
 · split
   · exact pl4928OK v (by omega) (by omega)
   · exact pl4930OK v (by omega) (by omega)
#print axioms findFYJ97OK
end A344388.FineRun
