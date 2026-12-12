import FXOwner
import FYG28
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc1680:boundaries 1680 packet1680=true:=by decide +kernel
abbrev pl1680 :=packetLookup 1680 packet1680
theorem pl1680OK (v:ℕ)(lo:1680≤v)(hi:v<1692):authentic v (pl1680 v):=by
  apply packet_auth 1680 _ packetOK1680 bc1680 v lo
  change v<1692
  exact hi
theorem bc1692:boundaries 1692 packet1692=true:=by decide +kernel
abbrev pl1692 :=packetLookup 1692 packet1692
theorem pl1692OK (v:ℕ)(lo:1692≤v)(hi:v<1704):authentic v (pl1692 v):=by
  apply packet_auth 1692 _ packetOK1692 bc1692 v lo
  change v<1704
  exact hi
theorem bc1704:boundaries 1704 packet1704=true:=by decide +kernel
abbrev pl1704 :=packetLookup 1704 packet1704
theorem pl1704OK (v:ℕ)(lo:1704≤v)(hi:v<1716):authentic v (pl1704 v):=by
  apply packet_auth 1704 _ packetOK1704 bc1704 v lo
  change v<1716
  exact hi
theorem bc1716:boundaries 1716 packet1716=true:=by decide +kernel
abbrev pl1716 :=packetLookup 1716 packet1716
theorem pl1716OK (v:ℕ)(lo:1716≤v)(hi:v<1728):authentic v (pl1716 v):=by
  apply packet_auth 1716 _ packetOK1716 bc1716 v lo
  change v<1728
  exact hi
theorem bc1728:boundaries 1728 packet1728=true:=by decide +kernel
abbrev pl1728 :=packetLookup 1728 packet1728
theorem pl1728OK (v:ℕ)(lo:1728≤v)(hi:v<1740):authentic v (pl1728 v):=by
  apply packet_auth 1728 _ packetOK1728 bc1728 v lo
  change v<1740
  exact hi
def findFYJ28 (v:ℕ):Column:=(if v<1704 then (if v<1692 then pl1680 v else pl1692 v) else (if v<1716 then pl1704 v else (if v<1728 then pl1716 v else pl1728 v)))
theorem findFYJ28OK (v:ℕ)(lo:1680≤v)(hi:v<1740):authentic v (findFYJ28 v):=by
 unfold findFYJ28
 split
 · split
   · exact pl1680OK v (by omega) (by omega)
   · exact pl1692OK v (by omega) (by omega)
 · split
   · exact pl1704OK v (by omega) (by omega)
   · split
     · exact pl1716OK v (by omega) (by omega)
     · exact pl1728OK v (by omega) (by omega)
#print axioms findFYJ28OK
end A344388.FineRun
