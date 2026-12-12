import FXOwner
import FYG115
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc5004:boundaries 5004 packet5004=true:=by decide +kernel
abbrev pl5004 :=packetLookup 5004 packet5004
theorem pl5004OK (v:ℕ)(lo:5004≤v)(hi:v<5005):authentic v (pl5004 v):=by
  apply packet_auth 5004 _ packetOK5004 bc5004 v lo
  change v<5005
  exact hi
theorem bc5005:boundaries 5005 packet5005=true:=by decide +kernel
abbrev pl5005 :=packetLookup 5005 packet5005
theorem pl5005OK (v:ℕ)(lo:5005≤v)(hi:v<5006):authentic v (pl5005 v):=by
  apply packet_auth 5005 _ packetOK5005 bc5005 v lo
  change v<5006
  exact hi
theorem bc5006:boundaries 5006 packet5006=true:=by decide +kernel
abbrev pl5006 :=packetLookup 5006 packet5006
theorem pl5006OK (v:ℕ)(lo:5006≤v)(hi:v<5007):authentic v (pl5006 v):=by
  apply packet_auth 5006 _ packetOK5006 bc5006 v lo
  change v<5007
  exact hi
def findFYJ115 (v:ℕ):Column:=(if v<5005 then pl5004 v else (if v<5006 then pl5005 v else pl5006 v))
theorem findFYJ115OK (v:ℕ)(lo:5004≤v)(hi:v<5007):authentic v (findFYJ115 v):=by
 unfold findFYJ115
 split
 · exact pl5004OK v (by omega) (by omega)
 · split
   · exact pl5005OK v (by omega) (by omega)
   · exact pl5006OK v (by omega) (by omega)
#print axioms findFYJ115OK
end A344388.FineRun
