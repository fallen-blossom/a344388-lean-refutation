import FXOwner
import FYG124
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc5044:boundaries 5044 packet5044=true:=by decide +kernel
abbrev pl5044 :=packetLookup 5044 packet5044
theorem pl5044OK (v:ℕ)(lo:5044≤v)(hi:v<5046):authentic v (pl5044 v):=by
  apply packet_auth 5044 _ packetOK5044 bc5044 v lo
  change v<5046
  exact hi
theorem bc5046:boundaries 5046 packet5046=true:=by decide +kernel
abbrev pl5046 :=packetLookup 5046 packet5046
theorem pl5046OK (v:ℕ)(lo:5046≤v)(hi:v<5048):authentic v (pl5046 v):=by
  apply packet_auth 5046 _ packetOK5046 bc5046 v lo
  change v<5048
  exact hi
theorem bc5048:boundaries 5048 packet5048=true:=by decide +kernel
abbrev pl5048 :=packetLookup 5048 packet5048
theorem pl5048OK (v:ℕ)(lo:5048≤v)(hi:v<5050):authentic v (pl5048 v):=by
  apply packet_auth 5048 _ packetOK5048 bc5048 v lo
  change v<5050
  exact hi
def findFYJ124 (v:ℕ):Column:=(if v<5046 then pl5044 v else (if v<5048 then pl5046 v else pl5048 v))
theorem findFYJ124OK (v:ℕ)(lo:5044≤v)(hi:v<5050):authentic v (findFYJ124 v):=by
 unfold findFYJ124
 split
 · exact pl5044OK v (by omega) (by omega)
 · split
   · exact pl5046OK v (by omega) (by omega)
   · exact pl5048OK v (by omega) (by omega)
#print axioms findFYJ124OK
end A344388.FineRun
