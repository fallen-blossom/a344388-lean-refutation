import FXOwner
import FYG56
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc3360:boundaries 3360 packet3360=true:=by decide +kernel
abbrev pl3360 :=packetLookup 3360 packet3360
theorem pl3360OK (v:ℕ)(lo:3360≤v)(hi:v<3372):authentic v (pl3360 v):=by
  apply packet_auth 3360 _ packetOK3360 bc3360 v lo
  change v<3372
  exact hi
theorem bc3372:boundaries 3372 packet3372=true:=by decide +kernel
abbrev pl3372 :=packetLookup 3372 packet3372
theorem pl3372OK (v:ℕ)(lo:3372≤v)(hi:v<3384):authentic v (pl3372 v):=by
  apply packet_auth 3372 _ packetOK3372 bc3372 v lo
  change v<3384
  exact hi
theorem bc3384:boundaries 3384 packet3384=true:=by decide +kernel
abbrev pl3384 :=packetLookup 3384 packet3384
theorem pl3384OK (v:ℕ)(lo:3384≤v)(hi:v<3396):authentic v (pl3384 v):=by
  apply packet_auth 3384 _ packetOK3384 bc3384 v lo
  change v<3396
  exact hi
theorem bc3396:boundaries 3396 packet3396=true:=by decide +kernel
abbrev pl3396 :=packetLookup 3396 packet3396
theorem pl3396OK (v:ℕ)(lo:3396≤v)(hi:v<3408):authentic v (pl3396 v):=by
  apply packet_auth 3396 _ packetOK3396 bc3396 v lo
  change v<3408
  exact hi
theorem bc3408:boundaries 3408 packet3408=true:=by decide +kernel
abbrev pl3408 :=packetLookup 3408 packet3408
theorem pl3408OK (v:ℕ)(lo:3408≤v)(hi:v<3420):authentic v (pl3408 v):=by
  apply packet_auth 3408 _ packetOK3408 bc3408 v lo
  change v<3420
  exact hi
def findFYJ56 (v:ℕ):Column:=(if v<3384 then (if v<3372 then pl3360 v else pl3372 v) else (if v<3396 then pl3384 v else (if v<3408 then pl3396 v else pl3408 v)))
theorem findFYJ56OK (v:ℕ)(lo:3360≤v)(hi:v<3420):authentic v (findFYJ56 v):=by
 unfold findFYJ56
 split
 · split
   · exact pl3360OK v (by omega) (by omega)
   · exact pl3372OK v (by omega) (by omega)
 · split
   · exact pl3384OK v (by omega) (by omega)
   · split
     · exact pl3396OK v (by omega) (by omega)
     · exact pl3408OK v (by omega) (by omega)
#print axioms findFYJ56OK
end A344388.FineRun
