import FXOwner
import FYG44
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc2640:boundaries 2640 packet2640=true:=by decide +kernel
abbrev pl2640 :=packetLookup 2640 packet2640
theorem pl2640OK (v:ℕ)(lo:2640≤v)(hi:v<2652):authentic v (pl2640 v):=by
  apply packet_auth 2640 _ packetOK2640 bc2640 v lo
  change v<2652
  exact hi
theorem bc2652:boundaries 2652 packet2652=true:=by decide +kernel
abbrev pl2652 :=packetLookup 2652 packet2652
theorem pl2652OK (v:ℕ)(lo:2652≤v)(hi:v<2664):authentic v (pl2652 v):=by
  apply packet_auth 2652 _ packetOK2652 bc2652 v lo
  change v<2664
  exact hi
theorem bc2664:boundaries 2664 packet2664=true:=by decide +kernel
abbrev pl2664 :=packetLookup 2664 packet2664
theorem pl2664OK (v:ℕ)(lo:2664≤v)(hi:v<2676):authentic v (pl2664 v):=by
  apply packet_auth 2664 _ packetOK2664 bc2664 v lo
  change v<2676
  exact hi
theorem bc2676:boundaries 2676 packet2676=true:=by decide +kernel
abbrev pl2676 :=packetLookup 2676 packet2676
theorem pl2676OK (v:ℕ)(lo:2676≤v)(hi:v<2688):authentic v (pl2676 v):=by
  apply packet_auth 2676 _ packetOK2676 bc2676 v lo
  change v<2688
  exact hi
theorem bc2688:boundaries 2688 packet2688=true:=by decide +kernel
abbrev pl2688 :=packetLookup 2688 packet2688
theorem pl2688OK (v:ℕ)(lo:2688≤v)(hi:v<2700):authentic v (pl2688 v):=by
  apply packet_auth 2688 _ packetOK2688 bc2688 v lo
  change v<2700
  exact hi
def findFYJ44 (v:ℕ):Column:=(if v<2664 then (if v<2652 then pl2640 v else pl2652 v) else (if v<2676 then pl2664 v else (if v<2688 then pl2676 v else pl2688 v)))
theorem findFYJ44OK (v:ℕ)(lo:2640≤v)(hi:v<2700):authentic v (findFYJ44 v):=by
 unfold findFYJ44
 split
 · split
   · exact pl2640OK v (by omega) (by omega)
   · exact pl2652OK v (by omega) (by omega)
 · split
   · exact pl2664OK v (by omega) (by omega)
   · split
     · exact pl2676OK v (by omega) (by omega)
     · exact pl2688OK v (by omega) (by omega)
#print axioms findFYJ44OK
end A344388.FineRun
