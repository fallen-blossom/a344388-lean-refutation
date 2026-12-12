import FXOwner
import FYG99
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4938:boundaries 4938 packet4938=true:=by decide +kernel
abbrev pl4938 :=packetLookup 4938 packet4938
theorem pl4938OK (v:ℕ)(lo:4938≤v)(hi:v<4940):authentic v (pl4938 v):=by
  apply packet_auth 4938 _ packetOK4938 bc4938 v lo
  change v<4940
  exact hi
theorem bc4940:boundaries 4940 packet4940=true:=by decide +kernel
abbrev pl4940 :=packetLookup 4940 packet4940
theorem pl4940OK (v:ℕ)(lo:4940≤v)(hi:v<4942):authentic v (pl4940 v):=by
  apply packet_auth 4940 _ packetOK4940 bc4940 v lo
  change v<4942
  exact hi
theorem bc4942:boundaries 4942 packet4942=true:=by decide +kernel
abbrev pl4942 :=packetLookup 4942 packet4942
theorem pl4942OK (v:ℕ)(lo:4942≤v)(hi:v<4944):authentic v (pl4942 v):=by
  apply packet_auth 4942 _ packetOK4942 bc4942 v lo
  change v<4944
  exact hi
def findFYJ99 (v:ℕ):Column:=(if v<4940 then pl4938 v else (if v<4942 then pl4940 v else pl4942 v))
theorem findFYJ99OK (v:ℕ)(lo:4938≤v)(hi:v<4944):authentic v (findFYJ99 v):=by
 unfold findFYJ99
 split
 · exact pl4938OK v (by omega) (by omega)
 · split
   · exact pl4940OK v (by omega) (by omega)
   · exact pl4942OK v (by omega) (by omega)
#print axioms findFYJ99OK
end A344388.FineRun
