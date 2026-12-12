import FXOwner
import FYG120
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc5024:boundaries 5024 packet5024=true:=by decide +kernel
abbrev pl5024 :=packetLookup 5024 packet5024
theorem pl5024OK (v:ℕ)(lo:5024≤v)(hi:v<5026):authentic v (pl5024 v):=by
  apply packet_auth 5024 _ packetOK5024 bc5024 v lo
  change v<5026
  exact hi
theorem bc5026:boundaries 5026 packet5026=true:=by decide +kernel
abbrev pl5026 :=packetLookup 5026 packet5026
theorem pl5026OK (v:ℕ)(lo:5026≤v)(hi:v<5028):authentic v (pl5026 v):=by
  apply packet_auth 5026 _ packetOK5026 bc5026 v lo
  change v<5028
  exact hi
def findFYJ120 (v:ℕ):Column:=(if v<5026 then pl5024 v else pl5026 v)
theorem findFYJ120OK (v:ℕ)(lo:5024≤v)(hi:v<5028):authentic v (findFYJ120 v):=by
 unfold findFYJ120
 split
 · exact pl5024OK v (by omega) (by omega)
 · exact pl5026OK v (by omega) (by omega)
#print axioms findFYJ120OK
end A344388.FineRun
