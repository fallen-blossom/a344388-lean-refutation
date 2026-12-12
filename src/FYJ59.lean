import FXOwner
import FYG59
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc3540:boundaries 3540 packet3540=true:=by decide +kernel
abbrev pl3540 :=packetLookup 3540 packet3540
theorem pl3540OK (v:ℕ)(lo:3540≤v)(hi:v<3552):authentic v (pl3540 v):=by
  apply packet_auth 3540 _ packetOK3540 bc3540 v lo
  change v<3552
  exact hi
theorem bc3552:boundaries 3552 packet3552=true:=by decide +kernel
abbrev pl3552 :=packetLookup 3552 packet3552
theorem pl3552OK (v:ℕ)(lo:3552≤v)(hi:v<3564):authentic v (pl3552 v):=by
  apply packet_auth 3552 _ packetOK3552 bc3552 v lo
  change v<3564
  exact hi
theorem bc3564:boundaries 3564 packet3564=true:=by decide +kernel
abbrev pl3564 :=packetLookup 3564 packet3564
theorem pl3564OK (v:ℕ)(lo:3564≤v)(hi:v<3576):authentic v (pl3564 v):=by
  apply packet_auth 3564 _ packetOK3564 bc3564 v lo
  change v<3576
  exact hi
theorem bc3576:boundaries 3576 packet3576=true:=by decide +kernel
abbrev pl3576 :=packetLookup 3576 packet3576
theorem pl3576OK (v:ℕ)(lo:3576≤v)(hi:v<3588):authentic v (pl3576 v):=by
  apply packet_auth 3576 _ packetOK3576 bc3576 v lo
  change v<3588
  exact hi
theorem bc3588:boundaries 3588 packet3588=true:=by decide +kernel
abbrev pl3588 :=packetLookup 3588 packet3588
theorem pl3588OK (v:ℕ)(lo:3588≤v)(hi:v<3600):authentic v (pl3588 v):=by
  apply packet_auth 3588 _ packetOK3588 bc3588 v lo
  change v<3600
  exact hi
def findFYJ59 (v:ℕ):Column:=(if v<3564 then (if v<3552 then pl3540 v else pl3552 v) else (if v<3576 then pl3564 v else (if v<3588 then pl3576 v else pl3588 v)))
theorem findFYJ59OK (v:ℕ)(lo:3540≤v)(hi:v<3600):authentic v (findFYJ59 v):=by
 unfold findFYJ59
 split
 · split
   · exact pl3540OK v (by omega) (by omega)
   · exact pl3552OK v (by omega) (by omega)
 · split
   · exact pl3564OK v (by omega) (by omega)
   · split
     · exact pl3576OK v (by omega) (by omega)
     · exact pl3588OK v (by omega) (by omega)
#print axioms findFYJ59OK
end A344388.FineRun
