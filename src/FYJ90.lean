import FXOwner
import FYG90
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4870:boundaries 4870 packet4870=true:=by decide +kernel
abbrev pl4870 :=packetLookup 4870 packet4870
theorem pl4870OK (v:ℕ)(lo:4870≤v)(hi:v<4873):authentic v (pl4870 v):=by
  apply packet_auth 4870 _ packetOK4870 bc4870 v lo
  change v<4873
  exact hi
theorem bc4873:boundaries 4873 packet4873=true:=by decide +kernel
abbrev pl4873 :=packetLookup 4873 packet4873
theorem pl4873OK (v:ℕ)(lo:4873≤v)(hi:v<4876):authentic v (pl4873 v):=by
  apply packet_auth 4873 _ packetOK4873 bc4873 v lo
  change v<4876
  exact hi
theorem bc4876:boundaries 4876 packet4876=true:=by decide +kernel
abbrev pl4876 :=packetLookup 4876 packet4876
theorem pl4876OK (v:ℕ)(lo:4876≤v)(hi:v<4879):authentic v (pl4876 v):=by
  apply packet_auth 4876 _ packetOK4876 bc4876 v lo
  change v<4879
  exact hi
def findFYJ90 (v:ℕ):Column:=(if v<4873 then pl4870 v else (if v<4876 then pl4873 v else pl4876 v))
theorem findFYJ90OK (v:ℕ)(lo:4870≤v)(hi:v<4879):authentic v (findFYJ90 v):=by
 unfold findFYJ90
 split
 · exact pl4870OK v (by omega) (by omega)
 · split
   · exact pl4873OK v (by omega) (by omega)
   · exact pl4876OK v (by omega) (by omega)
#print axioms findFYJ90OK
end A344388.FineRun
