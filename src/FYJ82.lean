import FXOwner
import FYG82
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4758:boundaries 4758 packet4758=true:=by decide +kernel
abbrev pl4758 :=packetLookup 4758 packet4758
theorem pl4758OK (v:ℕ)(lo:4758≤v)(hi:v<4765):authentic v (pl4758 v):=by
  apply packet_auth 4758 _ packetOK4758 bc4758 v lo
  change v<4765
  exact hi
theorem bc4765:boundaries 4765 packet4765=true:=by decide +kernel
abbrev pl4765 :=packetLookup 4765 packet4765
theorem pl4765OK (v:ℕ)(lo:4765≤v)(hi:v<4771):authentic v (pl4765 v):=by
  apply packet_auth 4765 _ packetOK4765 bc4765 v lo
  change v<4771
  exact hi
theorem bc4771:boundaries 4771 packet4771=true:=by decide +kernel
abbrev pl4771 :=packetLookup 4771 packet4771
theorem pl4771OK (v:ℕ)(lo:4771≤v)(hi:v<4777):authentic v (pl4771 v):=by
  apply packet_auth 4771 _ packetOK4771 bc4771 v lo
  change v<4777
  exact hi
def findFYJ82 (v:ℕ):Column:=(if v<4765 then pl4758 v else (if v<4771 then pl4765 v else pl4771 v))
theorem findFYJ82OK (v:ℕ)(lo:4758≤v)(hi:v<4777):authentic v (findFYJ82 v):=by
 unfold findFYJ82
 split
 · exact pl4758OK v (by omega) (by omega)
 · split
   · exact pl4765OK v (by omega) (by omega)
   · exact pl4771OK v (by omega) (by omega)
#print axioms findFYJ82OK
end A344388.FineRun
