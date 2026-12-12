import FXOwner
import FYG39
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc2340:boundaries 2340 packet2340=true:=by decide +kernel
abbrev pl2340 :=packetLookup 2340 packet2340
theorem pl2340OK (v:ℕ)(lo:2340≤v)(hi:v<2352):authentic v (pl2340 v):=by
  apply packet_auth 2340 _ packetOK2340 bc2340 v lo
  change v<2352
  exact hi
theorem bc2352:boundaries 2352 packet2352=true:=by decide +kernel
abbrev pl2352 :=packetLookup 2352 packet2352
theorem pl2352OK (v:ℕ)(lo:2352≤v)(hi:v<2364):authentic v (pl2352 v):=by
  apply packet_auth 2352 _ packetOK2352 bc2352 v lo
  change v<2364
  exact hi
theorem bc2364:boundaries 2364 packet2364=true:=by decide +kernel
abbrev pl2364 :=packetLookup 2364 packet2364
theorem pl2364OK (v:ℕ)(lo:2364≤v)(hi:v<2376):authentic v (pl2364 v):=by
  apply packet_auth 2364 _ packetOK2364 bc2364 v lo
  change v<2376
  exact hi
theorem bc2376:boundaries 2376 packet2376=true:=by decide +kernel
abbrev pl2376 :=packetLookup 2376 packet2376
theorem pl2376OK (v:ℕ)(lo:2376≤v)(hi:v<2388):authentic v (pl2376 v):=by
  apply packet_auth 2376 _ packetOK2376 bc2376 v lo
  change v<2388
  exact hi
theorem bc2388:boundaries 2388 packet2388=true:=by decide +kernel
abbrev pl2388 :=packetLookup 2388 packet2388
theorem pl2388OK (v:ℕ)(lo:2388≤v)(hi:v<2400):authentic v (pl2388 v):=by
  apply packet_auth 2388 _ packetOK2388 bc2388 v lo
  change v<2400
  exact hi
def findFYJ39 (v:ℕ):Column:=(if v<2364 then (if v<2352 then pl2340 v else pl2352 v) else (if v<2376 then pl2364 v else (if v<2388 then pl2376 v else pl2388 v)))
theorem findFYJ39OK (v:ℕ)(lo:2340≤v)(hi:v<2400):authentic v (findFYJ39 v):=by
 unfold findFYJ39
 split
 · split
   · exact pl2340OK v (by omega) (by omega)
   · exact pl2352OK v (by omega) (by omega)
 · split
   · exact pl2364OK v (by omega) (by omega)
   · split
     · exact pl2376OK v (by omega) (by omega)
     · exact pl2388OK v (by omega) (by omega)
#print axioms findFYJ39OK
end A344388.FineRun
