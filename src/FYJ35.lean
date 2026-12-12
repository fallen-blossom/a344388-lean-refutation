import FXOwner
import FYG35
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc2100:boundaries 2100 packet2100=true:=by decide +kernel
abbrev pl2100 :=packetLookup 2100 packet2100
theorem pl2100OK (v:ℕ)(lo:2100≤v)(hi:v<2112):authentic v (pl2100 v):=by
  apply packet_auth 2100 _ packetOK2100 bc2100 v lo
  change v<2112
  exact hi
theorem bc2112:boundaries 2112 packet2112=true:=by decide +kernel
abbrev pl2112 :=packetLookup 2112 packet2112
theorem pl2112OK (v:ℕ)(lo:2112≤v)(hi:v<2124):authentic v (pl2112 v):=by
  apply packet_auth 2112 _ packetOK2112 bc2112 v lo
  change v<2124
  exact hi
theorem bc2124:boundaries 2124 packet2124=true:=by decide +kernel
abbrev pl2124 :=packetLookup 2124 packet2124
theorem pl2124OK (v:ℕ)(lo:2124≤v)(hi:v<2136):authentic v (pl2124 v):=by
  apply packet_auth 2124 _ packetOK2124 bc2124 v lo
  change v<2136
  exact hi
theorem bc2136:boundaries 2136 packet2136=true:=by decide +kernel
abbrev pl2136 :=packetLookup 2136 packet2136
theorem pl2136OK (v:ℕ)(lo:2136≤v)(hi:v<2148):authentic v (pl2136 v):=by
  apply packet_auth 2136 _ packetOK2136 bc2136 v lo
  change v<2148
  exact hi
theorem bc2148:boundaries 2148 packet2148=true:=by decide +kernel
abbrev pl2148 :=packetLookup 2148 packet2148
theorem pl2148OK (v:ℕ)(lo:2148≤v)(hi:v<2160):authentic v (pl2148 v):=by
  apply packet_auth 2148 _ packetOK2148 bc2148 v lo
  change v<2160
  exact hi
def findFYJ35 (v:ℕ):Column:=(if v<2124 then (if v<2112 then pl2100 v else pl2112 v) else (if v<2136 then pl2124 v else (if v<2148 then pl2136 v else pl2148 v)))
theorem findFYJ35OK (v:ℕ)(lo:2100≤v)(hi:v<2160):authentic v (findFYJ35 v):=by
 unfold findFYJ35
 split
 · split
   · exact pl2100OK v (by omega) (by omega)
   · exact pl2112OK v (by omega) (by omega)
 · split
   · exact pl2124OK v (by omega) (by omega)
   · split
     · exact pl2136OK v (by omega) (by omega)
     · exact pl2148OK v (by omega) (by omega)
#print axioms findFYJ35OK
end A344388.FineRun
