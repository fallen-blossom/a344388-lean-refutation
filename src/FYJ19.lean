import FXOwner
import FYG19
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc1140:boundaries 1140 packet1140=true:=by decide +kernel
abbrev pl1140 :=packetLookup 1140 packet1140
theorem pl1140OK (v:ℕ)(lo:1140≤v)(hi:v<1152):authentic v (pl1140 v):=by
  apply packet_auth 1140 _ packetOK1140 bc1140 v lo
  change v<1152
  exact hi
theorem bc1152:boundaries 1152 packet1152=true:=by decide +kernel
abbrev pl1152 :=packetLookup 1152 packet1152
theorem pl1152OK (v:ℕ)(lo:1152≤v)(hi:v<1164):authentic v (pl1152 v):=by
  apply packet_auth 1152 _ packetOK1152 bc1152 v lo
  change v<1164
  exact hi
theorem bc1164:boundaries 1164 packet1164=true:=by decide +kernel
abbrev pl1164 :=packetLookup 1164 packet1164
theorem pl1164OK (v:ℕ)(lo:1164≤v)(hi:v<1176):authentic v (pl1164 v):=by
  apply packet_auth 1164 _ packetOK1164 bc1164 v lo
  change v<1176
  exact hi
theorem bc1176:boundaries 1176 packet1176=true:=by decide +kernel
abbrev pl1176 :=packetLookup 1176 packet1176
theorem pl1176OK (v:ℕ)(lo:1176≤v)(hi:v<1188):authentic v (pl1176 v):=by
  apply packet_auth 1176 _ packetOK1176 bc1176 v lo
  change v<1188
  exact hi
theorem bc1188:boundaries 1188 packet1188=true:=by decide +kernel
abbrev pl1188 :=packetLookup 1188 packet1188
theorem pl1188OK (v:ℕ)(lo:1188≤v)(hi:v<1200):authentic v (pl1188 v):=by
  apply packet_auth 1188 _ packetOK1188 bc1188 v lo
  change v<1200
  exact hi
def findFYJ19 (v:ℕ):Column:=(if v<1164 then (if v<1152 then pl1140 v else pl1152 v) else (if v<1176 then pl1164 v else (if v<1188 then pl1176 v else pl1188 v)))
theorem findFYJ19OK (v:ℕ)(lo:1140≤v)(hi:v<1200):authentic v (findFYJ19 v):=by
 unfold findFYJ19
 split
 · split
   · exact pl1140OK v (by omega) (by omega)
   · exact pl1152OK v (by omega) (by omega)
 · split
   · exact pl1164OK v (by omega) (by omega)
   · split
     · exact pl1176OK v (by omega) (by omega)
     · exact pl1188OK v (by omega) (by omega)
#print axioms findFYJ19OK
end A344388.FineRun
