import FXOwner
import FYG85
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4810:boundaries 4810 packet4810=true:=by decide +kernel
abbrev pl4810 :=packetLookup 4810 packet4810
theorem pl4810OK (v:ℕ)(lo:4810≤v)(hi:v<4815):authentic v (pl4810 v):=by
  apply packet_auth 4810 _ packetOK4810 bc4810 v lo
  change v<4815
  exact hi
theorem bc4815:boundaries 4815 packet4815=true:=by decide +kernel
abbrev pl4815 :=packetLookup 4815 packet4815
theorem pl4815OK (v:ℕ)(lo:4815≤v)(hi:v<4820):authentic v (pl4815 v):=by
  apply packet_auth 4815 _ packetOK4815 bc4815 v lo
  change v<4820
  exact hi
theorem bc4820:boundaries 4820 packet4820=true:=by decide +kernel
abbrev pl4820 :=packetLookup 4820 packet4820
theorem pl4820OK (v:ℕ)(lo:4820≤v)(hi:v<4825):authentic v (pl4820 v):=by
  apply packet_auth 4820 _ packetOK4820 bc4820 v lo
  change v<4825
  exact hi
def findFYJ85 (v:ℕ):Column:=(if v<4815 then pl4810 v else (if v<4820 then pl4815 v else pl4820 v))
theorem findFYJ85OK (v:ℕ)(lo:4810≤v)(hi:v<4825):authentic v (findFYJ85 v):=by
 unfold findFYJ85
 split
 · exact pl4810OK v (by omega) (by omega)
 · split
   · exact pl4815OK v (by omega) (by omega)
   · exact pl4820OK v (by omega) (by omega)
#print axioms findFYJ85OK
end A344388.FineRun
