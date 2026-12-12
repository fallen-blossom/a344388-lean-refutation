import FXOwner
import FYG38
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc2280:boundaries 2280 packet2280=true:=by decide +kernel
abbrev pl2280 :=packetLookup 2280 packet2280
theorem pl2280OK (v:ℕ)(lo:2280≤v)(hi:v<2292):authentic v (pl2280 v):=by
  apply packet_auth 2280 _ packetOK2280 bc2280 v lo
  change v<2292
  exact hi
theorem bc2292:boundaries 2292 packet2292=true:=by decide +kernel
abbrev pl2292 :=packetLookup 2292 packet2292
theorem pl2292OK (v:ℕ)(lo:2292≤v)(hi:v<2304):authentic v (pl2292 v):=by
  apply packet_auth 2292 _ packetOK2292 bc2292 v lo
  change v<2304
  exact hi
theorem bc2304:boundaries 2304 packet2304=true:=by decide +kernel
abbrev pl2304 :=packetLookup 2304 packet2304
theorem pl2304OK (v:ℕ)(lo:2304≤v)(hi:v<2316):authentic v (pl2304 v):=by
  apply packet_auth 2304 _ packetOK2304 bc2304 v lo
  change v<2316
  exact hi
theorem bc2316:boundaries 2316 packet2316=true:=by decide +kernel
abbrev pl2316 :=packetLookup 2316 packet2316
theorem pl2316OK (v:ℕ)(lo:2316≤v)(hi:v<2328):authentic v (pl2316 v):=by
  apply packet_auth 2316 _ packetOK2316 bc2316 v lo
  change v<2328
  exact hi
theorem bc2328:boundaries 2328 packet2328=true:=by decide +kernel
abbrev pl2328 :=packetLookup 2328 packet2328
theorem pl2328OK (v:ℕ)(lo:2328≤v)(hi:v<2340):authentic v (pl2328 v):=by
  apply packet_auth 2328 _ packetOK2328 bc2328 v lo
  change v<2340
  exact hi
def findFYJ38 (v:ℕ):Column:=(if v<2304 then (if v<2292 then pl2280 v else pl2292 v) else (if v<2316 then pl2304 v else (if v<2328 then pl2316 v else pl2328 v)))
theorem findFYJ38OK (v:ℕ)(lo:2280≤v)(hi:v<2340):authentic v (findFYJ38 v):=by
 unfold findFYJ38
 split
 · split
   · exact pl2280OK v (by omega) (by omega)
   · exact pl2292OK v (by omega) (by omega)
 · split
   · exact pl2304OK v (by omega) (by omega)
   · split
     · exact pl2316OK v (by omega) (by omega)
     · exact pl2328OK v (by omega) (by omega)
#print axioms findFYJ38OK
end A344388.FineRun
