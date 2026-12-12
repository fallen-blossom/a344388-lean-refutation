import FXOwner
import FYG83
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4777:boundaries 4777 packet4777=true:=by decide +kernel
abbrev pl4777 :=packetLookup 4777 packet4777
theorem pl4777OK (v:ℕ)(lo:4777≤v)(hi:v<4783):authentic v (pl4777 v):=by
  apply packet_auth 4777 _ packetOK4777 bc4777 v lo
  change v<4783
  exact hi
theorem bc4783:boundaries 4783 packet4783=true:=by decide +kernel
abbrev pl4783 :=packetLookup 4783 packet4783
theorem pl4783OK (v:ℕ)(lo:4783≤v)(hi:v<4789):authentic v (pl4783 v):=by
  apply packet_auth 4783 _ packetOK4783 bc4783 v lo
  change v<4789
  exact hi
theorem bc4789:boundaries 4789 packet4789=true:=by decide +kernel
abbrev pl4789 :=packetLookup 4789 packet4789
theorem pl4789OK (v:ℕ)(lo:4789≤v)(hi:v<4795):authentic v (pl4789 v):=by
  apply packet_auth 4789 _ packetOK4789 bc4789 v lo
  change v<4795
  exact hi
def findFYJ83 (v:ℕ):Column:=(if v<4783 then pl4777 v else (if v<4789 then pl4783 v else pl4789 v))
theorem findFYJ83OK (v:ℕ)(lo:4777≤v)(hi:v<4795):authentic v (findFYJ83 v):=by
 unfold findFYJ83
 split
 · exact pl4777OK v (by omega) (by omega)
 · split
   · exact pl4783OK v (by omega) (by omega)
   · exact pl4789OK v (by omega) (by omega)
#print axioms findFYJ83OK
end A344388.FineRun
