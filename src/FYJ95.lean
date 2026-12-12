import FXOwner
import FYG95
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4914:boundaries 4914 packet4914=true:=by decide +kernel
abbrev pl4914 :=packetLookup 4914 packet4914
theorem pl4914OK (v:ℕ)(lo:4914≤v)(hi:v<4916):authentic v (pl4914 v):=by
  apply packet_auth 4914 _ packetOK4914 bc4914 v lo
  change v<4916
  exact hi
theorem bc4916:boundaries 4916 packet4916=true:=by decide +kernel
abbrev pl4916 :=packetLookup 4916 packet4916
theorem pl4916OK (v:ℕ)(lo:4916≤v)(hi:v<4918):authentic v (pl4916 v):=by
  apply packet_auth 4916 _ packetOK4916 bc4916 v lo
  change v<4918
  exact hi
theorem bc4918:boundaries 4918 packet4918=true:=by decide +kernel
abbrev pl4918 :=packetLookup 4918 packet4918
theorem pl4918OK (v:ℕ)(lo:4918≤v)(hi:v<4920):authentic v (pl4918 v):=by
  apply packet_auth 4918 _ packetOK4918 bc4918 v lo
  change v<4920
  exact hi
def findFYJ95 (v:ℕ):Column:=(if v<4916 then pl4914 v else (if v<4918 then pl4916 v else pl4918 v))
theorem findFYJ95OK (v:ℕ)(lo:4914≤v)(hi:v<4920):authentic v (findFYJ95 v):=by
 unfold findFYJ95
 split
 · exact pl4914OK v (by omega) (by omega)
 · split
   · exact pl4916OK v (by omega) (by omega)
   · exact pl4918OK v (by omega) (by omega)
#print axioms findFYJ95OK
end A344388.FineRun
