import FXOwner
import FYG75
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4500:boundaries 4500 packet4500=true:=by decide +kernel
abbrev pl4500 :=packetLookup 4500 packet4500
theorem pl4500OK (v:ℕ)(lo:4500≤v)(hi:v<4512):authentic v (pl4500 v):=by
  apply packet_auth 4500 _ packetOK4500 bc4500 v lo
  change v<4512
  exact hi
theorem bc4512:boundaries 4512 packet4512=true:=by decide +kernel
abbrev pl4512 :=packetLookup 4512 packet4512
theorem pl4512OK (v:ℕ)(lo:4512≤v)(hi:v<4524):authentic v (pl4512 v):=by
  apply packet_auth 4512 _ packetOK4512 bc4512 v lo
  change v<4524
  exact hi
theorem bc4524:boundaries 4524 packet4524=true:=by decide +kernel
abbrev pl4524 :=packetLookup 4524 packet4524
theorem pl4524OK (v:ℕ)(lo:4524≤v)(hi:v<4536):authentic v (pl4524 v):=by
  apply packet_auth 4524 _ packetOK4524 bc4524 v lo
  change v<4536
  exact hi
theorem bc4536:boundaries 4536 packet4536=true:=by decide +kernel
abbrev pl4536 :=packetLookup 4536 packet4536
theorem pl4536OK (v:ℕ)(lo:4536≤v)(hi:v<4548):authentic v (pl4536 v):=by
  apply packet_auth 4536 _ packetOK4536 bc4536 v lo
  change v<4548
  exact hi
theorem bc4548:boundaries 4548 packet4548=true:=by decide +kernel
abbrev pl4548 :=packetLookup 4548 packet4548
theorem pl4548OK (v:ℕ)(lo:4548≤v)(hi:v<4560):authentic v (pl4548 v):=by
  apply packet_auth 4548 _ packetOK4548 bc4548 v lo
  change v<4560
  exact hi
def findFYJ75 (v:ℕ):Column:=(if v<4524 then (if v<4512 then pl4500 v else pl4512 v) else (if v<4536 then pl4524 v else (if v<4548 then pl4536 v else pl4548 v)))
theorem findFYJ75OK (v:ℕ)(lo:4500≤v)(hi:v<4560):authentic v (findFYJ75 v):=by
 unfold findFYJ75
 split
 · split
   · exact pl4500OK v (by omega) (by omega)
   · exact pl4512OK v (by omega) (by omega)
 · split
   · exact pl4524OK v (by omega) (by omega)
   · split
     · exact pl4536OK v (by omega) (by omega)
     · exact pl4548OK v (by omega) (by omega)
#print axioms findFYJ75OK
end A344388.FineRun
