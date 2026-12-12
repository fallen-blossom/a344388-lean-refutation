import FXOwner
import FYG73
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4380:boundaries 4380 packet4380=true:=by decide +kernel
abbrev pl4380 :=packetLookup 4380 packet4380
theorem pl4380OK (v:ℕ)(lo:4380≤v)(hi:v<4392):authentic v (pl4380 v):=by
  apply packet_auth 4380 _ packetOK4380 bc4380 v lo
  change v<4392
  exact hi
theorem bc4392:boundaries 4392 packet4392=true:=by decide +kernel
abbrev pl4392 :=packetLookup 4392 packet4392
theorem pl4392OK (v:ℕ)(lo:4392≤v)(hi:v<4404):authentic v (pl4392 v):=by
  apply packet_auth 4392 _ packetOK4392 bc4392 v lo
  change v<4404
  exact hi
theorem bc4404:boundaries 4404 packet4404=true:=by decide +kernel
abbrev pl4404 :=packetLookup 4404 packet4404
theorem pl4404OK (v:ℕ)(lo:4404≤v)(hi:v<4416):authentic v (pl4404 v):=by
  apply packet_auth 4404 _ packetOK4404 bc4404 v lo
  change v<4416
  exact hi
theorem bc4416:boundaries 4416 packet4416=true:=by decide +kernel
abbrev pl4416 :=packetLookup 4416 packet4416
theorem pl4416OK (v:ℕ)(lo:4416≤v)(hi:v<4428):authentic v (pl4416 v):=by
  apply packet_auth 4416 _ packetOK4416 bc4416 v lo
  change v<4428
  exact hi
theorem bc4428:boundaries 4428 packet4428=true:=by decide +kernel
abbrev pl4428 :=packetLookup 4428 packet4428
theorem pl4428OK (v:ℕ)(lo:4428≤v)(hi:v<4440):authentic v (pl4428 v):=by
  apply packet_auth 4428 _ packetOK4428 bc4428 v lo
  change v<4440
  exact hi
def findFYJ73 (v:ℕ):Column:=(if v<4404 then (if v<4392 then pl4380 v else pl4392 v) else (if v<4416 then pl4404 v else (if v<4428 then pl4416 v else pl4428 v)))
theorem findFYJ73OK (v:ℕ)(lo:4380≤v)(hi:v<4440):authentic v (findFYJ73 v):=by
 unfold findFYJ73
 split
 · split
   · exact pl4380OK v (by omega) (by omega)
   · exact pl4392OK v (by omega) (by omega)
 · split
   · exact pl4404OK v (by omega) (by omega)
   · split
     · exact pl4416OK v (by omega) (by omega)
     · exact pl4428OK v (by omega) (by omega)
#print axioms findFYJ73OK
end A344388.FineRun
