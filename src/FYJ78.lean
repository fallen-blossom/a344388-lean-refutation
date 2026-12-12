import FXOwner
import FYG78
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4655:boundaries 4655 packet4655=true:=by decide +kernel
abbrev pl4655 :=packetLookup 4655 packet4655
theorem pl4655OK (v:ℕ)(lo:4655≤v)(hi:v<4666):authentic v (pl4655 v):=by
  apply packet_auth 4655 _ packetOK4655 bc4655 v lo
  change v<4666
  exact hi
theorem bc4666:boundaries 4666 packet4666=true:=by decide +kernel
abbrev pl4666 :=packetLookup 4666 packet4666
theorem pl4666OK (v:ℕ)(lo:4666≤v)(hi:v<4676):authentic v (pl4666 v):=by
  apply packet_auth 4666 _ packetOK4666 bc4666 v lo
  change v<4676
  exact hi
theorem bc4676:boundaries 4676 packet4676=true:=by decide +kernel
abbrev pl4676 :=packetLookup 4676 packet4676
theorem pl4676OK (v:ℕ)(lo:4676≤v)(hi:v<4686):authentic v (pl4676 v):=by
  apply packet_auth 4676 _ packetOK4676 bc4676 v lo
  change v<4686
  exact hi
def findFYJ78 (v:ℕ):Column:=(if v<4666 then pl4655 v else (if v<4676 then pl4666 v else pl4676 v))
theorem findFYJ78OK (v:ℕ)(lo:4655≤v)(hi:v<4686):authentic v (findFYJ78 v):=by
 unfold findFYJ78
 split
 · exact pl4655OK v (by omega) (by omega)
 · split
   · exact pl4666OK v (by omega) (by omega)
   · exact pl4676OK v (by omega) (by omega)
#print axioms findFYJ78OK
end A344388.FineRun
