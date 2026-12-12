import FXOwner
import FYG16
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc960:boundaries 960 packet960=true:=by decide +kernel
abbrev pl960 :=packetLookup 960 packet960
theorem pl960OK (v:ℕ)(lo:960≤v)(hi:v<972):authentic v (pl960 v):=by
  apply packet_auth 960 _ packetOK960 bc960 v lo
  change v<972
  exact hi
theorem bc972:boundaries 972 packet972=true:=by decide +kernel
abbrev pl972 :=packetLookup 972 packet972
theorem pl972OK (v:ℕ)(lo:972≤v)(hi:v<984):authentic v (pl972 v):=by
  apply packet_auth 972 _ packetOK972 bc972 v lo
  change v<984
  exact hi
theorem bc984:boundaries 984 packet984=true:=by decide +kernel
abbrev pl984 :=packetLookup 984 packet984
theorem pl984OK (v:ℕ)(lo:984≤v)(hi:v<996):authentic v (pl984 v):=by
  apply packet_auth 984 _ packetOK984 bc984 v lo
  change v<996
  exact hi
theorem bc996:boundaries 996 packet996=true:=by decide +kernel
abbrev pl996 :=packetLookup 996 packet996
theorem pl996OK (v:ℕ)(lo:996≤v)(hi:v<1008):authentic v (pl996 v):=by
  apply packet_auth 996 _ packetOK996 bc996 v lo
  change v<1008
  exact hi
theorem bc1008:boundaries 1008 packet1008=true:=by decide +kernel
abbrev pl1008 :=packetLookup 1008 packet1008
theorem pl1008OK (v:ℕ)(lo:1008≤v)(hi:v<1020):authentic v (pl1008 v):=by
  apply packet_auth 1008 _ packetOK1008 bc1008 v lo
  change v<1020
  exact hi
def findFYJ16 (v:ℕ):Column:=(if v<984 then (if v<972 then pl960 v else pl972 v) else (if v<996 then pl984 v else (if v<1008 then pl996 v else pl1008 v)))
theorem findFYJ16OK (v:ℕ)(lo:960≤v)(hi:v<1020):authentic v (findFYJ16 v):=by
 unfold findFYJ16
 split
 · split
   · exact pl960OK v (by omega) (by omega)
   · exact pl972OK v (by omega) (by omega)
 · split
   · exact pl984OK v (by omega) (by omega)
   · split
     · exact pl996OK v (by omega) (by omega)
     · exact pl1008OK v (by omega) (by omega)
#print axioms findFYJ16OK
end A344388.FineRun
