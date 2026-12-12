import FXOwner
import FYG93
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4897:boundaries 4897 packet4897=true:=by decide +kernel
abbrev pl4897 :=packetLookup 4897 packet4897
theorem pl4897OK (v:ℕ)(lo:4897≤v)(hi:v<4900):authentic v (pl4897 v):=by
  apply packet_auth 4897 _ packetOK4897 bc4897 v lo
  change v<4900
  exact hi
theorem bc4900:boundaries 4900 packet4900=true:=by decide +kernel
abbrev pl4900 :=packetLookup 4900 packet4900
theorem pl4900OK (v:ℕ)(lo:4900≤v)(hi:v<4903):authentic v (pl4900 v):=by
  apply packet_auth 4900 _ packetOK4900 bc4900 v lo
  change v<4903
  exact hi
theorem bc4903:boundaries 4903 packet4903=true:=by decide +kernel
abbrev pl4903 :=packetLookup 4903 packet4903
theorem pl4903OK (v:ℕ)(lo:4903≤v)(hi:v<4906):authentic v (pl4903 v):=by
  apply packet_auth 4903 _ packetOK4903 bc4903 v lo
  change v<4906
  exact hi
def findFYJ93 (v:ℕ):Column:=(if v<4900 then pl4897 v else (if v<4903 then pl4900 v else pl4903 v))
theorem findFYJ93OK (v:ℕ)(lo:4897≤v)(hi:v<4906):authentic v (findFYJ93 v):=by
 unfold findFYJ93
 split
 · exact pl4897OK v (by omega) (by omega)
 · split
   · exact pl4900OK v (by omega) (by omega)
   · exact pl4903OK v (by omega) (by omega)
#print axioms findFYJ93OK
end A344388.FineRun
