import FXOwner
import FYG118
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc5016:boundaries 5016 packet5016=true:=by decide +kernel
abbrev pl5016 :=packetLookup 5016 packet5016
theorem pl5016OK (v:ℕ)(lo:5016≤v)(hi:v<5018):authentic v (pl5016 v):=by
  apply packet_auth 5016 _ packetOK5016 bc5016 v lo
  change v<5018
  exact hi
theorem bc5018:boundaries 5018 packet5018=true:=by decide +kernel
abbrev pl5018 :=packetLookup 5018 packet5018
theorem pl5018OK (v:ℕ)(lo:5018≤v)(hi:v<5020):authentic v (pl5018 v):=by
  apply packet_auth 5018 _ packetOK5018 bc5018 v lo
  change v<5020
  exact hi
def findFYJ118 (v:ℕ):Column:=(if v<5018 then pl5016 v else pl5018 v)
theorem findFYJ118OK (v:ℕ)(lo:5016≤v)(hi:v<5020):authentic v (findFYJ118 v):=by
 unfold findFYJ118
 split
 · exact pl5016OK v (by omega) (by omega)
 · exact pl5018OK v (by omega) (by omega)
#print axioms findFYJ118OK
end A344388.FineRun
