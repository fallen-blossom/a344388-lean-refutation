import FXOwner
import FYG31
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc1860:boundaries 1860 packet1860=true:=by decide +kernel
abbrev pl1860 :=packetLookup 1860 packet1860
theorem pl1860OK (v:ℕ)(lo:1860≤v)(hi:v<1872):authentic v (pl1860 v):=by
  apply packet_auth 1860 _ packetOK1860 bc1860 v lo
  change v<1872
  exact hi
theorem bc1872:boundaries 1872 packet1872=true:=by decide +kernel
abbrev pl1872 :=packetLookup 1872 packet1872
theorem pl1872OK (v:ℕ)(lo:1872≤v)(hi:v<1884):authentic v (pl1872 v):=by
  apply packet_auth 1872 _ packetOK1872 bc1872 v lo
  change v<1884
  exact hi
theorem bc1884:boundaries 1884 packet1884=true:=by decide +kernel
abbrev pl1884 :=packetLookup 1884 packet1884
theorem pl1884OK (v:ℕ)(lo:1884≤v)(hi:v<1896):authentic v (pl1884 v):=by
  apply packet_auth 1884 _ packetOK1884 bc1884 v lo
  change v<1896
  exact hi
theorem bc1896:boundaries 1896 packet1896=true:=by decide +kernel
abbrev pl1896 :=packetLookup 1896 packet1896
theorem pl1896OK (v:ℕ)(lo:1896≤v)(hi:v<1908):authentic v (pl1896 v):=by
  apply packet_auth 1896 _ packetOK1896 bc1896 v lo
  change v<1908
  exact hi
theorem bc1908:boundaries 1908 packet1908=true:=by decide +kernel
abbrev pl1908 :=packetLookup 1908 packet1908
theorem pl1908OK (v:ℕ)(lo:1908≤v)(hi:v<1920):authentic v (pl1908 v):=by
  apply packet_auth 1908 _ packetOK1908 bc1908 v lo
  change v<1920
  exact hi
def findFYJ31 (v:ℕ):Column:=(if v<1884 then (if v<1872 then pl1860 v else pl1872 v) else (if v<1896 then pl1884 v else (if v<1908 then pl1896 v else pl1908 v)))
theorem findFYJ31OK (v:ℕ)(lo:1860≤v)(hi:v<1920):authentic v (findFYJ31 v):=by
 unfold findFYJ31
 split
 · split
   · exact pl1860OK v (by omega) (by omega)
   · exact pl1872OK v (by omega) (by omega)
 · split
   · exact pl1884OK v (by omega) (by omega)
   · split
     · exact pl1896OK v (by omega) (by omega)
     · exact pl1908OK v (by omega) (by omega)
#print axioms findFYJ31OK
end A344388.FineRun
