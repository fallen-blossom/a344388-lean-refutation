import FXOwner
import FYG81
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4737:boundaries 4737 packet4737=true:=by decide +kernel
abbrev pl4737 :=packetLookup 4737 packet4737
theorem pl4737OK (v:ℕ)(lo:4737≤v)(hi:v<4744):authentic v (pl4737 v):=by
  apply packet_auth 4737 _ packetOK4737 bc4737 v lo
  change v<4744
  exact hi
theorem bc4744:boundaries 4744 packet4744=true:=by decide +kernel
abbrev pl4744 :=packetLookup 4744 packet4744
theorem pl4744OK (v:ℕ)(lo:4744≤v)(hi:v<4751):authentic v (pl4744 v):=by
  apply packet_auth 4744 _ packetOK4744 bc4744 v lo
  change v<4751
  exact hi
theorem bc4751:boundaries 4751 packet4751=true:=by decide +kernel
abbrev pl4751 :=packetLookup 4751 packet4751
theorem pl4751OK (v:ℕ)(lo:4751≤v)(hi:v<4758):authentic v (pl4751 v):=by
  apply packet_auth 4751 _ packetOK4751 bc4751 v lo
  change v<4758
  exact hi
def findFYJ81 (v:ℕ):Column:=(if v<4744 then pl4737 v else (if v<4751 then pl4744 v else pl4751 v))
theorem findFYJ81OK (v:ℕ)(lo:4737≤v)(hi:v<4758):authentic v (findFYJ81 v):=by
 unfold findFYJ81
 split
 · exact pl4737OK v (by omega) (by omega)
 · split
   · exact pl4744OK v (by omega) (by omega)
   · exact pl4751OK v (by omega) (by omega)
#print axioms findFYJ81OK
end A344388.FineRun
