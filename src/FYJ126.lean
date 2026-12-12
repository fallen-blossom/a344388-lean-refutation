import FXOwner
import FYG126
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc5059:boundaries 5059 packet5059=true:=by decide +kernel
abbrev pl5059 :=packetLookup 5059 packet5059
theorem pl5059OK (v:ℕ)(lo:5059≤v)(hi:v<5063):authentic v (pl5059 v):=by
  apply packet_auth 5059 _ packetOK5059 bc5059 v lo
  change v<5063
  exact hi
theorem bc5063:boundaries 5063 packet5063=true:=by decide +kernel
abbrev pl5063 :=packetLookup 5063 packet5063
theorem pl5063OK (v:ℕ)(lo:5063≤v)(hi:v<5068):authentic v (pl5063 v):=by
  apply packet_auth 5063 _ packetOK5063 bc5063 v lo
  change v<5068
  exact hi
theorem bc5068:boundaries 5068 packet5068=true:=by decide +kernel
abbrev pl5068 :=packetLookup 5068 packet5068
theorem pl5068OK (v:ℕ)(lo:5068≤v)(hi:v<5074):authentic v (pl5068 v):=by
  apply packet_auth 5068 _ packetOK5068 bc5068 v lo
  change v<5074
  exact hi
def findFYJ126 (v:ℕ):Column:=(if v<5063 then pl5059 v else (if v<5068 then pl5063 v else pl5068 v))
theorem findFYJ126OK (v:ℕ)(lo:5059≤v)(hi:v<5074):authentic v (findFYJ126 v):=by
 unfold findFYJ126
 split
 · exact pl5059OK v (by omega) (by omega)
 · split
   · exact pl5063OK v (by omega) (by omega)
   · exact pl5068OK v (by omega) (by omega)
#print axioms findFYJ126OK
end A344388.FineRun
