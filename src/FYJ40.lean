import FXOwner
import FYG40
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc2400:boundaries 2400 packet2400=true:=by decide +kernel
abbrev pl2400 :=packetLookup 2400 packet2400
theorem pl2400OK (v:ℕ)(lo:2400≤v)(hi:v<2412):authentic v (pl2400 v):=by
  apply packet_auth 2400 _ packetOK2400 bc2400 v lo
  change v<2412
  exact hi
theorem bc2412:boundaries 2412 packet2412=true:=by decide +kernel
abbrev pl2412 :=packetLookup 2412 packet2412
theorem pl2412OK (v:ℕ)(lo:2412≤v)(hi:v<2424):authentic v (pl2412 v):=by
  apply packet_auth 2412 _ packetOK2412 bc2412 v lo
  change v<2424
  exact hi
theorem bc2424:boundaries 2424 packet2424=true:=by decide +kernel
abbrev pl2424 :=packetLookup 2424 packet2424
theorem pl2424OK (v:ℕ)(lo:2424≤v)(hi:v<2436):authentic v (pl2424 v):=by
  apply packet_auth 2424 _ packetOK2424 bc2424 v lo
  change v<2436
  exact hi
theorem bc2436:boundaries 2436 packet2436=true:=by decide +kernel
abbrev pl2436 :=packetLookup 2436 packet2436
theorem pl2436OK (v:ℕ)(lo:2436≤v)(hi:v<2448):authentic v (pl2436 v):=by
  apply packet_auth 2436 _ packetOK2436 bc2436 v lo
  change v<2448
  exact hi
theorem bc2448:boundaries 2448 packet2448=true:=by decide +kernel
abbrev pl2448 :=packetLookup 2448 packet2448
theorem pl2448OK (v:ℕ)(lo:2448≤v)(hi:v<2460):authentic v (pl2448 v):=by
  apply packet_auth 2448 _ packetOK2448 bc2448 v lo
  change v<2460
  exact hi
def findFYJ40 (v:ℕ):Column:=(if v<2424 then (if v<2412 then pl2400 v else pl2412 v) else (if v<2436 then pl2424 v else (if v<2448 then pl2436 v else pl2448 v)))
theorem findFYJ40OK (v:ℕ)(lo:2400≤v)(hi:v<2460):authentic v (findFYJ40 v):=by
 unfold findFYJ40
 split
 · split
   · exact pl2400OK v (by omega) (by omega)
   · exact pl2412OK v (by omega) (by omega)
 · split
   · exact pl2424OK v (by omega) (by omega)
   · split
     · exact pl2436OK v (by omega) (by omega)
     · exact pl2448OK v (by omega) (by omega)
#print axioms findFYJ40OK
end A344388.FineRun
