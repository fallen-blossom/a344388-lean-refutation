import FXOwner
import FYG87
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4837:boundaries 4837 packet4837=true:=by decide +kernel
abbrev pl4837 :=packetLookup 4837 packet4837
theorem pl4837OK (v:ℕ)(lo:4837≤v)(hi:v<4841):authentic v (pl4837 v):=by
  apply packet_auth 4837 _ packetOK4837 bc4837 v lo
  change v<4841
  exact hi
theorem bc4841:boundaries 4841 packet4841=true:=by decide +kernel
abbrev pl4841 :=packetLookup 4841 packet4841
theorem pl4841OK (v:ℕ)(lo:4841≤v)(hi:v<4845):authentic v (pl4841 v):=by
  apply packet_auth 4841 _ packetOK4841 bc4841 v lo
  change v<4845
  exact hi
theorem bc4845:boundaries 4845 packet4845=true:=by decide +kernel
abbrev pl4845 :=packetLookup 4845 packet4845
theorem pl4845OK (v:ℕ)(lo:4845≤v)(hi:v<4849):authentic v (pl4845 v):=by
  apply packet_auth 4845 _ packetOK4845 bc4845 v lo
  change v<4849
  exact hi
def findFYJ87 (v:ℕ):Column:=(if v<4841 then pl4837 v else (if v<4845 then pl4841 v else pl4845 v))
theorem findFYJ87OK (v:ℕ)(lo:4837≤v)(hi:v<4849):authentic v (findFYJ87 v):=by
 unfold findFYJ87
 split
 · exact pl4837OK v (by omega) (by omega)
 · split
   · exact pl4841OK v (by omega) (by omega)
   · exact pl4845OK v (by omega) (by omega)
#print axioms findFYJ87OK
end A344388.FineRun
