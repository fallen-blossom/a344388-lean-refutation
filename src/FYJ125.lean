import FXOwner
import FYG125
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc5050:boundaries 5050 packet5050=true:=by decide +kernel
abbrev pl5050 :=packetLookup 5050 packet5050
theorem pl5050OK (v:ℕ)(lo:5050≤v)(hi:v<5053):authentic v (pl5050 v):=by
  apply packet_auth 5050 _ packetOK5050 bc5050 v lo
  change v<5053
  exact hi
theorem bc5053:boundaries 5053 packet5053=true:=by decide +kernel
abbrev pl5053 :=packetLookup 5053 packet5053
theorem pl5053OK (v:ℕ)(lo:5053≤v)(hi:v<5056):authentic v (pl5053 v):=by
  apply packet_auth 5053 _ packetOK5053 bc5053 v lo
  change v<5056
  exact hi
theorem bc5056:boundaries 5056 packet5056=true:=by decide +kernel
abbrev pl5056 :=packetLookup 5056 packet5056
theorem pl5056OK (v:ℕ)(lo:5056≤v)(hi:v<5059):authentic v (pl5056 v):=by
  apply packet_auth 5056 _ packetOK5056 bc5056 v lo
  change v<5059
  exact hi
def findFYJ125 (v:ℕ):Column:=(if v<5053 then pl5050 v else (if v<5056 then pl5053 v else pl5056 v))
theorem findFYJ125OK (v:ℕ)(lo:5050≤v)(hi:v<5059):authentic v (findFYJ125 v):=by
 unfold findFYJ125
 split
 · exact pl5050OK v (by omega) (by omega)
 · split
   · exact pl5053OK v (by omega) (by omega)
   · exact pl5056OK v (by omega) (by omega)
#print axioms findFYJ125OK
end A344388.FineRun
