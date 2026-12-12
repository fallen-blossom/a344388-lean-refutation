import FXOwner
import FYG30
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc1800:boundaries 1800 packet1800=true:=by decide +kernel
abbrev pl1800 :=packetLookup 1800 packet1800
theorem pl1800OK (v:ℕ)(lo:1800≤v)(hi:v<1812):authentic v (pl1800 v):=by
  apply packet_auth 1800 _ packetOK1800 bc1800 v lo
  change v<1812
  exact hi
theorem bc1812:boundaries 1812 packet1812=true:=by decide +kernel
abbrev pl1812 :=packetLookup 1812 packet1812
theorem pl1812OK (v:ℕ)(lo:1812≤v)(hi:v<1824):authentic v (pl1812 v):=by
  apply packet_auth 1812 _ packetOK1812 bc1812 v lo
  change v<1824
  exact hi
theorem bc1824:boundaries 1824 packet1824=true:=by decide +kernel
abbrev pl1824 :=packetLookup 1824 packet1824
theorem pl1824OK (v:ℕ)(lo:1824≤v)(hi:v<1836):authentic v (pl1824 v):=by
  apply packet_auth 1824 _ packetOK1824 bc1824 v lo
  change v<1836
  exact hi
theorem bc1836:boundaries 1836 packet1836=true:=by decide +kernel
abbrev pl1836 :=packetLookup 1836 packet1836
theorem pl1836OK (v:ℕ)(lo:1836≤v)(hi:v<1848):authentic v (pl1836 v):=by
  apply packet_auth 1836 _ packetOK1836 bc1836 v lo
  change v<1848
  exact hi
theorem bc1848:boundaries 1848 packet1848=true:=by decide +kernel
abbrev pl1848 :=packetLookup 1848 packet1848
theorem pl1848OK (v:ℕ)(lo:1848≤v)(hi:v<1860):authentic v (pl1848 v):=by
  apply packet_auth 1848 _ packetOK1848 bc1848 v lo
  change v<1860
  exact hi
def findFYJ30 (v:ℕ):Column:=(if v<1824 then (if v<1812 then pl1800 v else pl1812 v) else (if v<1836 then pl1824 v else (if v<1848 then pl1836 v else pl1848 v)))
theorem findFYJ30OK (v:ℕ)(lo:1800≤v)(hi:v<1860):authentic v (findFYJ30 v):=by
 unfold findFYJ30
 split
 · split
   · exact pl1800OK v (by omega) (by omega)
   · exact pl1812OK v (by omega) (by omega)
 · split
   · exact pl1824OK v (by omega) (by omega)
   · split
     · exact pl1836OK v (by omega) (by omega)
     · exact pl1848OK v (by omega) (by omega)
#print axioms findFYJ30OK
end A344388.FineRun
