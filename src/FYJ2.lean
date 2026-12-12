import FXOwner
import FYG2
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc120:boundaries 120 packet120=true:=by decide +kernel
abbrev pl120 :=packetLookup 120 packet120
theorem pl120OK (v:ℕ)(lo:120≤v)(hi:v<132):authentic v (pl120 v):=by
  apply packet_auth 120 _ packetOK120 bc120 v lo
  change v<132
  exact hi
theorem bc132:boundaries 132 packet132=true:=by decide +kernel
abbrev pl132 :=packetLookup 132 packet132
theorem pl132OK (v:ℕ)(lo:132≤v)(hi:v<144):authentic v (pl132 v):=by
  apply packet_auth 132 _ packetOK132 bc132 v lo
  change v<144
  exact hi
theorem bc144:boundaries 144 packet144=true:=by decide +kernel
abbrev pl144 :=packetLookup 144 packet144
theorem pl144OK (v:ℕ)(lo:144≤v)(hi:v<156):authentic v (pl144 v):=by
  apply packet_auth 144 _ packetOK144 bc144 v lo
  change v<156
  exact hi
theorem bc156:boundaries 156 packet156=true:=by decide +kernel
abbrev pl156 :=packetLookup 156 packet156
theorem pl156OK (v:ℕ)(lo:156≤v)(hi:v<168):authentic v (pl156 v):=by
  apply packet_auth 156 _ packetOK156 bc156 v lo
  change v<168
  exact hi
theorem bc168:boundaries 168 packet168=true:=by decide +kernel
abbrev pl168 :=packetLookup 168 packet168
theorem pl168OK (v:ℕ)(lo:168≤v)(hi:v<180):authentic v (pl168 v):=by
  apply packet_auth 168 _ packetOK168 bc168 v lo
  change v<180
  exact hi
def findFYJ2 (v:ℕ):Column:=(if v<144 then (if v<132 then pl120 v else pl132 v) else (if v<156 then pl144 v else (if v<168 then pl156 v else pl168 v)))
theorem findFYJ2OK (v:ℕ)(lo:120≤v)(hi:v<180):authentic v (findFYJ2 v):=by
 unfold findFYJ2
 split
 · split
   · exact pl120OK v (by omega) (by omega)
   · exact pl132OK v (by omega) (by omega)
 · split
   · exact pl144OK v (by omega) (by omega)
   · split
     · exact pl156OK v (by omega) (by omega)
     · exact pl168OK v (by omega) (by omega)
#print axioms findFYJ2OK
end A344388.FineRun
