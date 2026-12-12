import FXOwner
import FYG108
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4980:boundaries 4980 packet4980=true:=by decide +kernel
abbrev pl4980 :=packetLookup 4980 packet4980
theorem pl4980OK (v:ℕ)(lo:4980≤v)(hi:v<4982):authentic v (pl4980 v):=by
  apply packet_auth 4980 _ packetOK4980 bc4980 v lo
  change v<4982
  exact hi
theorem bc4982:boundaries 4982 packet4982=true:=by decide +kernel
abbrev pl4982 :=packetLookup 4982 packet4982
theorem pl4982OK (v:ℕ)(lo:4982≤v)(hi:v<4984):authentic v (pl4982 v):=by
  apply packet_auth 4982 _ packetOK4982 bc4982 v lo
  change v<4984
  exact hi
def findFYJ108 (v:ℕ):Column:=(if v<4982 then pl4980 v else pl4982 v)
theorem findFYJ108OK (v:ℕ)(lo:4980≤v)(hi:v<4984):authentic v (findFYJ108 v):=by
 unfold findFYJ108
 split
 · exact pl4980OK v (by omega) (by omega)
 · exact pl4982OK v (by omega) (by omega)
#print axioms findFYJ108OK
end A344388.FineRun
