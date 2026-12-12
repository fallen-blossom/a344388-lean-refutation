import FXOwner
import FYG29
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc1740:boundaries 1740 packet1740=true:=by decide +kernel
abbrev pl1740 :=packetLookup 1740 packet1740
theorem pl1740OK (v:ℕ)(lo:1740≤v)(hi:v<1752):authentic v (pl1740 v):=by
  apply packet_auth 1740 _ packetOK1740 bc1740 v lo
  change v<1752
  exact hi
theorem bc1752:boundaries 1752 packet1752=true:=by decide +kernel
abbrev pl1752 :=packetLookup 1752 packet1752
theorem pl1752OK (v:ℕ)(lo:1752≤v)(hi:v<1764):authentic v (pl1752 v):=by
  apply packet_auth 1752 _ packetOK1752 bc1752 v lo
  change v<1764
  exact hi
theorem bc1764:boundaries 1764 packet1764=true:=by decide +kernel
abbrev pl1764 :=packetLookup 1764 packet1764
theorem pl1764OK (v:ℕ)(lo:1764≤v)(hi:v<1776):authentic v (pl1764 v):=by
  apply packet_auth 1764 _ packetOK1764 bc1764 v lo
  change v<1776
  exact hi
theorem bc1776:boundaries 1776 packet1776=true:=by decide +kernel
abbrev pl1776 :=packetLookup 1776 packet1776
theorem pl1776OK (v:ℕ)(lo:1776≤v)(hi:v<1788):authentic v (pl1776 v):=by
  apply packet_auth 1776 _ packetOK1776 bc1776 v lo
  change v<1788
  exact hi
theorem bc1788:boundaries 1788 packet1788=true:=by decide +kernel
abbrev pl1788 :=packetLookup 1788 packet1788
theorem pl1788OK (v:ℕ)(lo:1788≤v)(hi:v<1800):authentic v (pl1788 v):=by
  apply packet_auth 1788 _ packetOK1788 bc1788 v lo
  change v<1800
  exact hi
def findFYJ29 (v:ℕ):Column:=(if v<1764 then (if v<1752 then pl1740 v else pl1752 v) else (if v<1776 then pl1764 v else (if v<1788 then pl1776 v else pl1788 v)))
theorem findFYJ29OK (v:ℕ)(lo:1740≤v)(hi:v<1800):authentic v (findFYJ29 v):=by
 unfold findFYJ29
 split
 · split
   · exact pl1740OK v (by omega) (by omega)
   · exact pl1752OK v (by omega) (by omega)
 · split
   · exact pl1764OK v (by omega) (by omega)
   · split
     · exact pl1776OK v (by omega) (by omega)
     · exact pl1788OK v (by omega) (by omega)
#print axioms findFYJ29OK
end A344388.FineRun
