import FXOwner
import FYG32
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc1920:boundaries 1920 packet1920=true:=by decide +kernel
abbrev pl1920 :=packetLookup 1920 packet1920
theorem pl1920OK (v:ℕ)(lo:1920≤v)(hi:v<1932):authentic v (pl1920 v):=by
  apply packet_auth 1920 _ packetOK1920 bc1920 v lo
  change v<1932
  exact hi
theorem bc1932:boundaries 1932 packet1932=true:=by decide +kernel
abbrev pl1932 :=packetLookup 1932 packet1932
theorem pl1932OK (v:ℕ)(lo:1932≤v)(hi:v<1944):authentic v (pl1932 v):=by
  apply packet_auth 1932 _ packetOK1932 bc1932 v lo
  change v<1944
  exact hi
theorem bc1944:boundaries 1944 packet1944=true:=by decide +kernel
abbrev pl1944 :=packetLookup 1944 packet1944
theorem pl1944OK (v:ℕ)(lo:1944≤v)(hi:v<1956):authentic v (pl1944 v):=by
  apply packet_auth 1944 _ packetOK1944 bc1944 v lo
  change v<1956
  exact hi
theorem bc1956:boundaries 1956 packet1956=true:=by decide +kernel
abbrev pl1956 :=packetLookup 1956 packet1956
theorem pl1956OK (v:ℕ)(lo:1956≤v)(hi:v<1968):authentic v (pl1956 v):=by
  apply packet_auth 1956 _ packetOK1956 bc1956 v lo
  change v<1968
  exact hi
theorem bc1968:boundaries 1968 packet1968=true:=by decide +kernel
abbrev pl1968 :=packetLookup 1968 packet1968
theorem pl1968OK (v:ℕ)(lo:1968≤v)(hi:v<1980):authentic v (pl1968 v):=by
  apply packet_auth 1968 _ packetOK1968 bc1968 v lo
  change v<1980
  exact hi
def findFYJ32 (v:ℕ):Column:=(if v<1944 then (if v<1932 then pl1920 v else pl1932 v) else (if v<1956 then pl1944 v else (if v<1968 then pl1956 v else pl1968 v)))
theorem findFYJ32OK (v:ℕ)(lo:1920≤v)(hi:v<1980):authentic v (findFYJ32 v):=by
 unfold findFYJ32
 split
 · split
   · exact pl1920OK v (by omega) (by omega)
   · exact pl1932OK v (by omega) (by omega)
 · split
   · exact pl1944OK v (by omega) (by omega)
   · split
     · exact pl1956OK v (by omega) (by omega)
     · exact pl1968OK v (by omega) (by omega)
#print axioms findFYJ32OK
end A344388.FineRun
