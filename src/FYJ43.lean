import FXOwner
import FYG43
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc2580:boundaries 2580 packet2580=true:=by decide +kernel
abbrev pl2580 :=packetLookup 2580 packet2580
theorem pl2580OK (v:ℕ)(lo:2580≤v)(hi:v<2592):authentic v (pl2580 v):=by
  apply packet_auth 2580 _ packetOK2580 bc2580 v lo
  change v<2592
  exact hi
theorem bc2592:boundaries 2592 packet2592=true:=by decide +kernel
abbrev pl2592 :=packetLookup 2592 packet2592
theorem pl2592OK (v:ℕ)(lo:2592≤v)(hi:v<2604):authentic v (pl2592 v):=by
  apply packet_auth 2592 _ packetOK2592 bc2592 v lo
  change v<2604
  exact hi
theorem bc2604:boundaries 2604 packet2604=true:=by decide +kernel
abbrev pl2604 :=packetLookup 2604 packet2604
theorem pl2604OK (v:ℕ)(lo:2604≤v)(hi:v<2616):authentic v (pl2604 v):=by
  apply packet_auth 2604 _ packetOK2604 bc2604 v lo
  change v<2616
  exact hi
theorem bc2616:boundaries 2616 packet2616=true:=by decide +kernel
abbrev pl2616 :=packetLookup 2616 packet2616
theorem pl2616OK (v:ℕ)(lo:2616≤v)(hi:v<2628):authentic v (pl2616 v):=by
  apply packet_auth 2616 _ packetOK2616 bc2616 v lo
  change v<2628
  exact hi
theorem bc2628:boundaries 2628 packet2628=true:=by decide +kernel
abbrev pl2628 :=packetLookup 2628 packet2628
theorem pl2628OK (v:ℕ)(lo:2628≤v)(hi:v<2640):authentic v (pl2628 v):=by
  apply packet_auth 2628 _ packetOK2628 bc2628 v lo
  change v<2640
  exact hi
def findFYJ43 (v:ℕ):Column:=(if v<2604 then (if v<2592 then pl2580 v else pl2592 v) else (if v<2616 then pl2604 v else (if v<2628 then pl2616 v else pl2628 v)))
theorem findFYJ43OK (v:ℕ)(lo:2580≤v)(hi:v<2640):authentic v (findFYJ43 v):=by
 unfold findFYJ43
 split
 · split
   · exact pl2580OK v (by omega) (by omega)
   · exact pl2592OK v (by omega) (by omega)
 · split
   · exact pl2604OK v (by omega) (by omega)
   · split
     · exact pl2616OK v (by omega) (by omega)
     · exact pl2628OK v (by omega) (by omega)
#print axioms findFYJ43OK
end A344388.FineRun
