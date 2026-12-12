import FXOwner
import FYG123
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc5038:boundaries 5038 packet5038=true:=by decide +kernel
abbrev pl5038 :=packetLookup 5038 packet5038
theorem pl5038OK (v:ℕ)(lo:5038≤v)(hi:v<5040):authentic v (pl5038 v):=by
  apply packet_auth 5038 _ packetOK5038 bc5038 v lo
  change v<5040
  exact hi
theorem bc5040:boundaries 5040 packet5040=true:=by decide +kernel
abbrev pl5040 :=packetLookup 5040 packet5040
theorem pl5040OK (v:ℕ)(lo:5040≤v)(hi:v<5042):authentic v (pl5040 v):=by
  apply packet_auth 5040 _ packetOK5040 bc5040 v lo
  change v<5042
  exact hi
theorem bc5042:boundaries 5042 packet5042=true:=by decide +kernel
abbrev pl5042 :=packetLookup 5042 packet5042
theorem pl5042OK (v:ℕ)(lo:5042≤v)(hi:v<5044):authentic v (pl5042 v):=by
  apply packet_auth 5042 _ packetOK5042 bc5042 v lo
  change v<5044
  exact hi
def findFYJ123 (v:ℕ):Column:=(if v<5040 then pl5038 v else (if v<5042 then pl5040 v else pl5042 v))
theorem findFYJ123OK (v:ℕ)(lo:5038≤v)(hi:v<5044):authentic v (findFYJ123 v):=by
 unfold findFYJ123
 split
 · exact pl5038OK v (by omega) (by omega)
 · split
   · exact pl5040OK v (by omega) (by omega)
   · exact pl5042OK v (by omega) (by omega)
#print axioms findFYJ123OK
end A344388.FineRun
