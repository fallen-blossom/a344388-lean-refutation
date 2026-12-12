import FXOwner
import FYG55
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc3300:boundaries 3300 packet3300=true:=by decide +kernel
abbrev pl3300 :=packetLookup 3300 packet3300
theorem pl3300OK (v:ℕ)(lo:3300≤v)(hi:v<3312):authentic v (pl3300 v):=by
  apply packet_auth 3300 _ packetOK3300 bc3300 v lo
  change v<3312
  exact hi
theorem bc3312:boundaries 3312 packet3312=true:=by decide +kernel
abbrev pl3312 :=packetLookup 3312 packet3312
theorem pl3312OK (v:ℕ)(lo:3312≤v)(hi:v<3324):authentic v (pl3312 v):=by
  apply packet_auth 3312 _ packetOK3312 bc3312 v lo
  change v<3324
  exact hi
theorem bc3324:boundaries 3324 packet3324=true:=by decide +kernel
abbrev pl3324 :=packetLookup 3324 packet3324
theorem pl3324OK (v:ℕ)(lo:3324≤v)(hi:v<3336):authentic v (pl3324 v):=by
  apply packet_auth 3324 _ packetOK3324 bc3324 v lo
  change v<3336
  exact hi
theorem bc3336:boundaries 3336 packet3336=true:=by decide +kernel
abbrev pl3336 :=packetLookup 3336 packet3336
theorem pl3336OK (v:ℕ)(lo:3336≤v)(hi:v<3348):authentic v (pl3336 v):=by
  apply packet_auth 3336 _ packetOK3336 bc3336 v lo
  change v<3348
  exact hi
theorem bc3348:boundaries 3348 packet3348=true:=by decide +kernel
abbrev pl3348 :=packetLookup 3348 packet3348
theorem pl3348OK (v:ℕ)(lo:3348≤v)(hi:v<3360):authentic v (pl3348 v):=by
  apply packet_auth 3348 _ packetOK3348 bc3348 v lo
  change v<3360
  exact hi
def findFYJ55 (v:ℕ):Column:=(if v<3324 then (if v<3312 then pl3300 v else pl3312 v) else (if v<3336 then pl3324 v else (if v<3348 then pl3336 v else pl3348 v)))
theorem findFYJ55OK (v:ℕ)(lo:3300≤v)(hi:v<3360):authentic v (findFYJ55 v):=by
 unfold findFYJ55
 split
 · split
   · exact pl3300OK v (by omega) (by omega)
   · exact pl3312OK v (by omega) (by omega)
 · split
   · exact pl3324OK v (by omega) (by omega)
   · split
     · exact pl3336OK v (by omega) (by omega)
     · exact pl3348OK v (by omega) (by omega)
#print axioms findFYJ55OK
end A344388.FineRun
