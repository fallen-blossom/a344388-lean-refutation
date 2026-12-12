import FXOwner
import FYG98
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4932:boundaries 4932 packet4932=true:=by decide +kernel
abbrev pl4932 :=packetLookup 4932 packet4932
theorem pl4932OK (v:ℕ)(lo:4932≤v)(hi:v<4934):authentic v (pl4932 v):=by
  apply packet_auth 4932 _ packetOK4932 bc4932 v lo
  change v<4934
  exact hi
theorem bc4934:boundaries 4934 packet4934=true:=by decide +kernel
abbrev pl4934 :=packetLookup 4934 packet4934
theorem pl4934OK (v:ℕ)(lo:4934≤v)(hi:v<4936):authentic v (pl4934 v):=by
  apply packet_auth 4934 _ packetOK4934 bc4934 v lo
  change v<4936
  exact hi
theorem bc4936:boundaries 4936 packet4936=true:=by decide +kernel
abbrev pl4936 :=packetLookup 4936 packet4936
theorem pl4936OK (v:ℕ)(lo:4936≤v)(hi:v<4938):authentic v (pl4936 v):=by
  apply packet_auth 4936 _ packetOK4936 bc4936 v lo
  change v<4938
  exact hi
def findFYJ98 (v:ℕ):Column:=(if v<4934 then pl4932 v else (if v<4936 then pl4934 v else pl4936 v))
theorem findFYJ98OK (v:ℕ)(lo:4932≤v)(hi:v<4938):authentic v (findFYJ98 v):=by
 unfold findFYJ98
 split
 · exact pl4932OK v (by omega) (by omega)
 · split
   · exact pl4934OK v (by omega) (by omega)
   · exact pl4936OK v (by omega) (by omega)
#print axioms findFYJ98OK
end A344388.FineRun
