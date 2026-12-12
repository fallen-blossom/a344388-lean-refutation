import FXOwner
import FYG74
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4440:boundaries 4440 packet4440=true:=by decide +kernel
abbrev pl4440 :=packetLookup 4440 packet4440
theorem pl4440OK (v:ℕ)(lo:4440≤v)(hi:v<4452):authentic v (pl4440 v):=by
  apply packet_auth 4440 _ packetOK4440 bc4440 v lo
  change v<4452
  exact hi
theorem bc4452:boundaries 4452 packet4452=true:=by decide +kernel
abbrev pl4452 :=packetLookup 4452 packet4452
theorem pl4452OK (v:ℕ)(lo:4452≤v)(hi:v<4464):authentic v (pl4452 v):=by
  apply packet_auth 4452 _ packetOK4452 bc4452 v lo
  change v<4464
  exact hi
theorem bc4464:boundaries 4464 packet4464=true:=by decide +kernel
abbrev pl4464 :=packetLookup 4464 packet4464
theorem pl4464OK (v:ℕ)(lo:4464≤v)(hi:v<4476):authentic v (pl4464 v):=by
  apply packet_auth 4464 _ packetOK4464 bc4464 v lo
  change v<4476
  exact hi
theorem bc4476:boundaries 4476 packet4476=true:=by decide +kernel
abbrev pl4476 :=packetLookup 4476 packet4476
theorem pl4476OK (v:ℕ)(lo:4476≤v)(hi:v<4488):authentic v (pl4476 v):=by
  apply packet_auth 4476 _ packetOK4476 bc4476 v lo
  change v<4488
  exact hi
theorem bc4488:boundaries 4488 packet4488=true:=by decide +kernel
abbrev pl4488 :=packetLookup 4488 packet4488
theorem pl4488OK (v:ℕ)(lo:4488≤v)(hi:v<4500):authentic v (pl4488 v):=by
  apply packet_auth 4488 _ packetOK4488 bc4488 v lo
  change v<4500
  exact hi
def findFYJ74 (v:ℕ):Column:=(if v<4464 then (if v<4452 then pl4440 v else pl4452 v) else (if v<4476 then pl4464 v else (if v<4488 then pl4476 v else pl4488 v)))
theorem findFYJ74OK (v:ℕ)(lo:4440≤v)(hi:v<4500):authentic v (findFYJ74 v):=by
 unfold findFYJ74
 split
 · split
   · exact pl4440OK v (by omega) (by omega)
   · exact pl4452OK v (by omega) (by omega)
 · split
   · exact pl4464OK v (by omega) (by omega)
   · split
     · exact pl4476OK v (by omega) (by omega)
     · exact pl4488OK v (by omega) (by omega)
#print axioms findFYJ74OK
end A344388.FineRun
