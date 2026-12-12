import FXOwner
import FYG37
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc2220:boundaries 2220 packet2220=true:=by decide +kernel
abbrev pl2220 :=packetLookup 2220 packet2220
theorem pl2220OK (v:ℕ)(lo:2220≤v)(hi:v<2232):authentic v (pl2220 v):=by
  apply packet_auth 2220 _ packetOK2220 bc2220 v lo
  change v<2232
  exact hi
theorem bc2232:boundaries 2232 packet2232=true:=by decide +kernel
abbrev pl2232 :=packetLookup 2232 packet2232
theorem pl2232OK (v:ℕ)(lo:2232≤v)(hi:v<2244):authentic v (pl2232 v):=by
  apply packet_auth 2232 _ packetOK2232 bc2232 v lo
  change v<2244
  exact hi
theorem bc2244:boundaries 2244 packet2244=true:=by decide +kernel
abbrev pl2244 :=packetLookup 2244 packet2244
theorem pl2244OK (v:ℕ)(lo:2244≤v)(hi:v<2256):authentic v (pl2244 v):=by
  apply packet_auth 2244 _ packetOK2244 bc2244 v lo
  change v<2256
  exact hi
theorem bc2256:boundaries 2256 packet2256=true:=by decide +kernel
abbrev pl2256 :=packetLookup 2256 packet2256
theorem pl2256OK (v:ℕ)(lo:2256≤v)(hi:v<2268):authentic v (pl2256 v):=by
  apply packet_auth 2256 _ packetOK2256 bc2256 v lo
  change v<2268
  exact hi
theorem bc2268:boundaries 2268 packet2268=true:=by decide +kernel
abbrev pl2268 :=packetLookup 2268 packet2268
theorem pl2268OK (v:ℕ)(lo:2268≤v)(hi:v<2280):authentic v (pl2268 v):=by
  apply packet_auth 2268 _ packetOK2268 bc2268 v lo
  change v<2280
  exact hi
def findFYJ37 (v:ℕ):Column:=(if v<2244 then (if v<2232 then pl2220 v else pl2232 v) else (if v<2256 then pl2244 v else (if v<2268 then pl2256 v else pl2268 v)))
theorem findFYJ37OK (v:ℕ)(lo:2220≤v)(hi:v<2280):authentic v (findFYJ37 v):=by
 unfold findFYJ37
 split
 · split
   · exact pl2220OK v (by omega) (by omega)
   · exact pl2232OK v (by omega) (by omega)
 · split
   · exact pl2244OK v (by omega) (by omega)
   · split
     · exact pl2256OK v (by omega) (by omega)
     · exact pl2268OK v (by omega) (by omega)
#print axioms findFYJ37OK
end A344388.FineRun
