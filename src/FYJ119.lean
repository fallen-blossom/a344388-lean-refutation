import FXOwner
import FYG119
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc5020:boundaries 5020 packet5020=true:=by decide +kernel
abbrev pl5020 :=packetLookup 5020 packet5020
theorem pl5020OK (v:ℕ)(lo:5020≤v)(hi:v<5022):authentic v (pl5020 v):=by
  apply packet_auth 5020 _ packetOK5020 bc5020 v lo
  change v<5022
  exact hi
theorem bc5022:boundaries 5022 packet5022=true:=by decide +kernel
abbrev pl5022 :=packetLookup 5022 packet5022
theorem pl5022OK (v:ℕ)(lo:5022≤v)(hi:v<5024):authentic v (pl5022 v):=by
  apply packet_auth 5022 _ packetOK5022 bc5022 v lo
  change v<5024
  exact hi
def findFYJ119 (v:ℕ):Column:=(if v<5022 then pl5020 v else pl5022 v)
theorem findFYJ119OK (v:ℕ)(lo:5020≤v)(hi:v<5024):authentic v (findFYJ119 v):=by
 unfold findFYJ119
 split
 · exact pl5020OK v (by omega) (by omega)
 · exact pl5022OK v (by omega) (by omega)
#print axioms findFYJ119OK
end A344388.FineRun
