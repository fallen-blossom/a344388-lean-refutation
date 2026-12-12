import FXOwner
import FYG5
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc300:boundaries 300 packet300=true:=by decide +kernel
abbrev pl300 :=packetLookup 300 packet300
theorem pl300OK (v:ℕ)(lo:300≤v)(hi:v<312):authentic v (pl300 v):=by
  apply packet_auth 300 _ packetOK300 bc300 v lo
  change v<312
  exact hi
theorem bc312:boundaries 312 packet312=true:=by decide +kernel
abbrev pl312 :=packetLookup 312 packet312
theorem pl312OK (v:ℕ)(lo:312≤v)(hi:v<324):authentic v (pl312 v):=by
  apply packet_auth 312 _ packetOK312 bc312 v lo
  change v<324
  exact hi
theorem bc324:boundaries 324 packet324=true:=by decide +kernel
abbrev pl324 :=packetLookup 324 packet324
theorem pl324OK (v:ℕ)(lo:324≤v)(hi:v<336):authentic v (pl324 v):=by
  apply packet_auth 324 _ packetOK324 bc324 v lo
  change v<336
  exact hi
theorem bc336:boundaries 336 packet336=true:=by decide +kernel
abbrev pl336 :=packetLookup 336 packet336
theorem pl336OK (v:ℕ)(lo:336≤v)(hi:v<348):authentic v (pl336 v):=by
  apply packet_auth 336 _ packetOK336 bc336 v lo
  change v<348
  exact hi
theorem bc348:boundaries 348 packet348=true:=by decide +kernel
abbrev pl348 :=packetLookup 348 packet348
theorem pl348OK (v:ℕ)(lo:348≤v)(hi:v<360):authentic v (pl348 v):=by
  apply packet_auth 348 _ packetOK348 bc348 v lo
  change v<360
  exact hi
def findFYJ5 (v:ℕ):Column:=(if v<324 then (if v<312 then pl300 v else pl312 v) else (if v<336 then pl324 v else (if v<348 then pl336 v else pl348 v)))
theorem findFYJ5OK (v:ℕ)(lo:300≤v)(hi:v<360):authentic v (findFYJ5 v):=by
 unfold findFYJ5
 split
 · split
   · exact pl300OK v (by omega) (by omega)
   · exact pl312OK v (by omega) (by omega)
 · split
   · exact pl324OK v (by omega) (by omega)
   · split
     · exact pl336OK v (by omega) (by omega)
     · exact pl348OK v (by omega) (by omega)
#print axioms findFYJ5OK
end A344388.FineRun
