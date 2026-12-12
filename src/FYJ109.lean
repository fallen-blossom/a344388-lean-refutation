import FXOwner
import FYG109
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4984:boundaries 4984 packet4984=true:=by decide +kernel
abbrev pl4984 :=packetLookup 4984 packet4984
theorem pl4984OK (v:ℕ)(lo:4984≤v)(hi:v<4986):authentic v (pl4984 v):=by
  apply packet_auth 4984 _ packetOK4984 bc4984 v lo
  change v<4986
  exact hi
theorem bc4986:boundaries 4986 packet4986=true:=by decide +kernel
abbrev pl4986 :=packetLookup 4986 packet4986
theorem pl4986OK (v:ℕ)(lo:4986≤v)(hi:v<4987):authentic v (pl4986 v):=by
  apply packet_auth 4986 _ packetOK4986 bc4986 v lo
  change v<4987
  exact hi
theorem bc4987:boundaries 4987 packet4987=true:=by decide +kernel
abbrev pl4987 :=packetLookup 4987 packet4987
theorem pl4987OK (v:ℕ)(lo:4987≤v)(hi:v<4988):authentic v (pl4987 v):=by
  apply packet_auth 4987 _ packetOK4987 bc4987 v lo
  change v<4988
  exact hi
def findFYJ109 (v:ℕ):Column:=(if v<4986 then pl4984 v else (if v<4987 then pl4986 v else pl4987 v))
theorem findFYJ109OK (v:ℕ)(lo:4984≤v)(hi:v<4988):authentic v (findFYJ109 v):=by
 unfold findFYJ109
 split
 · exact pl4984OK v (by omega) (by omega)
 · split
   · exact pl4986OK v (by omega) (by omega)
   · exact pl4987OK v (by omega) (by omega)
#print axioms findFYJ109OK
end A344388.FineRun
