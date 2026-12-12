import FXOwner
import FYG113
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4998:boundaries 4998 packet4998=true:=by decide +kernel
abbrev pl4998 :=packetLookup 4998 packet4998
theorem pl4998OK (v:ℕ)(lo:4998≤v)(hi:v<4999):authentic v (pl4998 v):=by
  apply packet_auth 4998 _ packetOK4998 bc4998 v lo
  change v<4999
  exact hi
theorem bc4999:boundaries 4999 packet4999=true:=by decide +kernel
abbrev pl4999 :=packetLookup 4999 packet4999
theorem pl4999OK (v:ℕ)(lo:4999≤v)(hi:v<5000):authentic v (pl4999 v):=by
  apply packet_auth 4999 _ packetOK4999 bc4999 v lo
  change v<5000
  exact hi
theorem bc5000:boundaries 5000 packet5000=true:=by decide +kernel
abbrev pl5000 :=packetLookup 5000 packet5000
theorem pl5000OK (v:ℕ)(lo:5000≤v)(hi:v<5001):authentic v (pl5000 v):=by
  apply packet_auth 5000 _ packetOK5000 bc5000 v lo
  change v<5001
  exact hi
def findFYJ113 (v:ℕ):Column:=(if v<4999 then pl4998 v else (if v<5000 then pl4999 v else pl5000 v))
theorem findFYJ113OK (v:ℕ)(lo:4998≤v)(hi:v<5001):authentic v (findFYJ113 v):=by
 unfold findFYJ113
 split
 · exact pl4998OK v (by omega) (by omega)
 · split
   · exact pl4999OK v (by omega) (by omega)
   · exact pl5000OK v (by omega) (by omega)
#print axioms findFYJ113OK
end A344388.FineRun
