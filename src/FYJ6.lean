import FXOwner
import FYG6
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc360:boundaries 360 packet360=true:=by decide +kernel
abbrev pl360 :=packetLookup 360 packet360
theorem pl360OK (v:ℕ)(lo:360≤v)(hi:v<372):authentic v (pl360 v):=by
  apply packet_auth 360 _ packetOK360 bc360 v lo
  change v<372
  exact hi
theorem bc372:boundaries 372 packet372=true:=by decide +kernel
abbrev pl372 :=packetLookup 372 packet372
theorem pl372OK (v:ℕ)(lo:372≤v)(hi:v<384):authentic v (pl372 v):=by
  apply packet_auth 372 _ packetOK372 bc372 v lo
  change v<384
  exact hi
theorem bc384:boundaries 384 packet384=true:=by decide +kernel
abbrev pl384 :=packetLookup 384 packet384
theorem pl384OK (v:ℕ)(lo:384≤v)(hi:v<396):authentic v (pl384 v):=by
  apply packet_auth 384 _ packetOK384 bc384 v lo
  change v<396
  exact hi
theorem bc396:boundaries 396 packet396=true:=by decide +kernel
abbrev pl396 :=packetLookup 396 packet396
theorem pl396OK (v:ℕ)(lo:396≤v)(hi:v<408):authentic v (pl396 v):=by
  apply packet_auth 396 _ packetOK396 bc396 v lo
  change v<408
  exact hi
theorem bc408:boundaries 408 packet408=true:=by decide +kernel
abbrev pl408 :=packetLookup 408 packet408
theorem pl408OK (v:ℕ)(lo:408≤v)(hi:v<420):authentic v (pl408 v):=by
  apply packet_auth 408 _ packetOK408 bc408 v lo
  change v<420
  exact hi
def findFYJ6 (v:ℕ):Column:=(if v<384 then (if v<372 then pl360 v else pl372 v) else (if v<396 then pl384 v else (if v<408 then pl396 v else pl408 v)))
theorem findFYJ6OK (v:ℕ)(lo:360≤v)(hi:v<420):authentic v (findFYJ6 v):=by
 unfold findFYJ6
 split
 · split
   · exact pl360OK v (by omega) (by omega)
   · exact pl372OK v (by omega) (by omega)
 · split
   · exact pl384OK v (by omega) (by omega)
   · split
     · exact pl396OK v (by omega) (by omega)
     · exact pl408OK v (by omega) (by omega)
#print axioms findFYJ6OK
end A344388.FineRun
