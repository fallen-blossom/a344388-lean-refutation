import FXOwner
import FYG122
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc5032:boundaries 5032 packet5032=true:=by decide +kernel
abbrev pl5032 :=packetLookup 5032 packet5032
theorem pl5032OK (v:ℕ)(lo:5032≤v)(hi:v<5034):authentic v (pl5032 v):=by
  apply packet_auth 5032 _ packetOK5032 bc5032 v lo
  change v<5034
  exact hi
theorem bc5034:boundaries 5034 packet5034=true:=by decide +kernel
abbrev pl5034 :=packetLookup 5034 packet5034
theorem pl5034OK (v:ℕ)(lo:5034≤v)(hi:v<5036):authentic v (pl5034 v):=by
  apply packet_auth 5034 _ packetOK5034 bc5034 v lo
  change v<5036
  exact hi
theorem bc5036:boundaries 5036 packet5036=true:=by decide +kernel
abbrev pl5036 :=packetLookup 5036 packet5036
theorem pl5036OK (v:ℕ)(lo:5036≤v)(hi:v<5038):authentic v (pl5036 v):=by
  apply packet_auth 5036 _ packetOK5036 bc5036 v lo
  change v<5038
  exact hi
def findFYJ122 (v:ℕ):Column:=(if v<5034 then pl5032 v else (if v<5036 then pl5034 v else pl5036 v))
theorem findFYJ122OK (v:ℕ)(lo:5032≤v)(hi:v<5038):authentic v (findFYJ122 v):=by
 unfold findFYJ122
 split
 · exact pl5032OK v (by omega) (by omega)
 · split
   · exact pl5034OK v (by omega) (by omega)
   · exact pl5036OK v (by omega) (by omega)
#print axioms findFYJ122OK
end A344388.FineRun
