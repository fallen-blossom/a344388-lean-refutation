import FXOwner
import FYG92
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4888:boundaries 4888 packet4888=true:=by decide +kernel
abbrev pl4888 :=packetLookup 4888 packet4888
theorem pl4888OK (v:ℕ)(lo:4888≤v)(hi:v<4891):authentic v (pl4888 v):=by
  apply packet_auth 4888 _ packetOK4888 bc4888 v lo
  change v<4891
  exact hi
theorem bc4891:boundaries 4891 packet4891=true:=by decide +kernel
abbrev pl4891 :=packetLookup 4891 packet4891
theorem pl4891OK (v:ℕ)(lo:4891≤v)(hi:v<4894):authentic v (pl4891 v):=by
  apply packet_auth 4891 _ packetOK4891 bc4891 v lo
  change v<4894
  exact hi
theorem bc4894:boundaries 4894 packet4894=true:=by decide +kernel
abbrev pl4894 :=packetLookup 4894 packet4894
theorem pl4894OK (v:ℕ)(lo:4894≤v)(hi:v<4897):authentic v (pl4894 v):=by
  apply packet_auth 4894 _ packetOK4894 bc4894 v lo
  change v<4897
  exact hi
def findFYJ92 (v:ℕ):Column:=(if v<4891 then pl4888 v else (if v<4894 then pl4891 v else pl4894 v))
theorem findFYJ92OK (v:ℕ)(lo:4888≤v)(hi:v<4897):authentic v (findFYJ92 v):=by
 unfold findFYJ92
 split
 · exact pl4888OK v (by omega) (by omega)
 · split
   · exact pl4891OK v (by omega) (by omega)
   · exact pl4894OK v (by omega) (by omega)
#print axioms findFYJ92OK
end A344388.FineRun
