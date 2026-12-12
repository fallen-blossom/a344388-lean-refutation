import FXOwner
import FYG41
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc2460:boundaries 2460 packet2460=true:=by decide +kernel
abbrev pl2460 :=packetLookup 2460 packet2460
theorem pl2460OK (v:ℕ)(lo:2460≤v)(hi:v<2472):authentic v (pl2460 v):=by
  apply packet_auth 2460 _ packetOK2460 bc2460 v lo
  change v<2472
  exact hi
theorem bc2472:boundaries 2472 packet2472=true:=by decide +kernel
abbrev pl2472 :=packetLookup 2472 packet2472
theorem pl2472OK (v:ℕ)(lo:2472≤v)(hi:v<2484):authentic v (pl2472 v):=by
  apply packet_auth 2472 _ packetOK2472 bc2472 v lo
  change v<2484
  exact hi
theorem bc2484:boundaries 2484 packet2484=true:=by decide +kernel
abbrev pl2484 :=packetLookup 2484 packet2484
theorem pl2484OK (v:ℕ)(lo:2484≤v)(hi:v<2496):authentic v (pl2484 v):=by
  apply packet_auth 2484 _ packetOK2484 bc2484 v lo
  change v<2496
  exact hi
theorem bc2496:boundaries 2496 packet2496=true:=by decide +kernel
abbrev pl2496 :=packetLookup 2496 packet2496
theorem pl2496OK (v:ℕ)(lo:2496≤v)(hi:v<2508):authentic v (pl2496 v):=by
  apply packet_auth 2496 _ packetOK2496 bc2496 v lo
  change v<2508
  exact hi
theorem bc2508:boundaries 2508 packet2508=true:=by decide +kernel
abbrev pl2508 :=packetLookup 2508 packet2508
theorem pl2508OK (v:ℕ)(lo:2508≤v)(hi:v<2520):authentic v (pl2508 v):=by
  apply packet_auth 2508 _ packetOK2508 bc2508 v lo
  change v<2520
  exact hi
def findFYJ41 (v:ℕ):Column:=(if v<2484 then (if v<2472 then pl2460 v else pl2472 v) else (if v<2496 then pl2484 v else (if v<2508 then pl2496 v else pl2508 v)))
theorem findFYJ41OK (v:ℕ)(lo:2460≤v)(hi:v<2520):authentic v (findFYJ41 v):=by
 unfold findFYJ41
 split
 · split
   · exact pl2460OK v (by omega) (by omega)
   · exact pl2472OK v (by omega) (by omega)
 · split
   · exact pl2484OK v (by omega) (by omega)
   · split
     · exact pl2496OK v (by omega) (by omega)
     · exact pl2508OK v (by omega) (by omega)
#print axioms findFYJ41OK
end A344388.FineRun
