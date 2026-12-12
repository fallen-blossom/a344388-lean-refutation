import FXOwner
import FYG114
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc5001:boundaries 5001 packet5001=true:=by decide +kernel
abbrev pl5001 :=packetLookup 5001 packet5001
theorem pl5001OK (v:ℕ)(lo:5001≤v)(hi:v<5002):authentic v (pl5001 v):=by
  apply packet_auth 5001 _ packetOK5001 bc5001 v lo
  change v<5002
  exact hi
theorem bc5002:boundaries 5002 packet5002=true:=by decide +kernel
abbrev pl5002 :=packetLookup 5002 packet5002
theorem pl5002OK (v:ℕ)(lo:5002≤v)(hi:v<5003):authentic v (pl5002 v):=by
  apply packet_auth 5002 _ packetOK5002 bc5002 v lo
  change v<5003
  exact hi
theorem bc5003:boundaries 5003 packet5003=true:=by decide +kernel
abbrev pl5003 :=packetLookup 5003 packet5003
theorem pl5003OK (v:ℕ)(lo:5003≤v)(hi:v<5004):authentic v (pl5003 v):=by
  apply packet_auth 5003 _ packetOK5003 bc5003 v lo
  change v<5004
  exact hi
def findFYJ114 (v:ℕ):Column:=(if v<5002 then pl5001 v else (if v<5003 then pl5002 v else pl5003 v))
theorem findFYJ114OK (v:ℕ)(lo:5001≤v)(hi:v<5004):authentic v (findFYJ114 v):=by
 unfold findFYJ114
 split
 · exact pl5001OK v (by omega) (by omega)
 · split
   · exact pl5002OK v (by omega) (by omega)
   · exact pl5003OK v (by omega) (by omega)
#print axioms findFYJ114OK
end A344388.FineRun
