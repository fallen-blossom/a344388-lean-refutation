import FXOwner
import FYG23
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc1380:boundaries 1380 packet1380=true:=by decide +kernel
abbrev pl1380 :=packetLookup 1380 packet1380
theorem pl1380OK (v:ℕ)(lo:1380≤v)(hi:v<1392):authentic v (pl1380 v):=by
  apply packet_auth 1380 _ packetOK1380 bc1380 v lo
  change v<1392
  exact hi
theorem bc1392:boundaries 1392 packet1392=true:=by decide +kernel
abbrev pl1392 :=packetLookup 1392 packet1392
theorem pl1392OK (v:ℕ)(lo:1392≤v)(hi:v<1404):authentic v (pl1392 v):=by
  apply packet_auth 1392 _ packetOK1392 bc1392 v lo
  change v<1404
  exact hi
theorem bc1404:boundaries 1404 packet1404=true:=by decide +kernel
abbrev pl1404 :=packetLookup 1404 packet1404
theorem pl1404OK (v:ℕ)(lo:1404≤v)(hi:v<1416):authentic v (pl1404 v):=by
  apply packet_auth 1404 _ packetOK1404 bc1404 v lo
  change v<1416
  exact hi
theorem bc1416:boundaries 1416 packet1416=true:=by decide +kernel
abbrev pl1416 :=packetLookup 1416 packet1416
theorem pl1416OK (v:ℕ)(lo:1416≤v)(hi:v<1428):authentic v (pl1416 v):=by
  apply packet_auth 1416 _ packetOK1416 bc1416 v lo
  change v<1428
  exact hi
theorem bc1428:boundaries 1428 packet1428=true:=by decide +kernel
abbrev pl1428 :=packetLookup 1428 packet1428
theorem pl1428OK (v:ℕ)(lo:1428≤v)(hi:v<1440):authentic v (pl1428 v):=by
  apply packet_auth 1428 _ packetOK1428 bc1428 v lo
  change v<1440
  exact hi
def findFYJ23 (v:ℕ):Column:=(if v<1404 then (if v<1392 then pl1380 v else pl1392 v) else (if v<1416 then pl1404 v else (if v<1428 then pl1416 v else pl1428 v)))
theorem findFYJ23OK (v:ℕ)(lo:1380≤v)(hi:v<1440):authentic v (findFYJ23 v):=by
 unfold findFYJ23
 split
 · split
   · exact pl1380OK v (by omega) (by omega)
   · exact pl1392OK v (by omega) (by omega)
 · split
   · exact pl1404OK v (by omega) (by omega)
   · split
     · exact pl1416OK v (by omega) (by omega)
     · exact pl1428OK v (by omega) (by omega)
#print axioms findFYJ23OK
end A344388.FineRun
