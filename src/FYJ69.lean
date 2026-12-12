import FXOwner
import FYG69
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4140:boundaries 4140 packet4140=true:=by decide +kernel
abbrev pl4140 :=packetLookup 4140 packet4140
theorem pl4140OK (v:ℕ)(lo:4140≤v)(hi:v<4152):authentic v (pl4140 v):=by
  apply packet_auth 4140 _ packetOK4140 bc4140 v lo
  change v<4152
  exact hi
theorem bc4152:boundaries 4152 packet4152=true:=by decide +kernel
abbrev pl4152 :=packetLookup 4152 packet4152
theorem pl4152OK (v:ℕ)(lo:4152≤v)(hi:v<4164):authentic v (pl4152 v):=by
  apply packet_auth 4152 _ packetOK4152 bc4152 v lo
  change v<4164
  exact hi
theorem bc4164:boundaries 4164 packet4164=true:=by decide +kernel
abbrev pl4164 :=packetLookup 4164 packet4164
theorem pl4164OK (v:ℕ)(lo:4164≤v)(hi:v<4176):authentic v (pl4164 v):=by
  apply packet_auth 4164 _ packetOK4164 bc4164 v lo
  change v<4176
  exact hi
theorem bc4176:boundaries 4176 packet4176=true:=by decide +kernel
abbrev pl4176 :=packetLookup 4176 packet4176
theorem pl4176OK (v:ℕ)(lo:4176≤v)(hi:v<4188):authentic v (pl4176 v):=by
  apply packet_auth 4176 _ packetOK4176 bc4176 v lo
  change v<4188
  exact hi
theorem bc4188:boundaries 4188 packet4188=true:=by decide +kernel
abbrev pl4188 :=packetLookup 4188 packet4188
theorem pl4188OK (v:ℕ)(lo:4188≤v)(hi:v<4200):authentic v (pl4188 v):=by
  apply packet_auth 4188 _ packetOK4188 bc4188 v lo
  change v<4200
  exact hi
def findFYJ69 (v:ℕ):Column:=(if v<4164 then (if v<4152 then pl4140 v else pl4152 v) else (if v<4176 then pl4164 v else (if v<4188 then pl4176 v else pl4188 v)))
theorem findFYJ69OK (v:ℕ)(lo:4140≤v)(hi:v<4200):authentic v (findFYJ69 v):=by
 unfold findFYJ69
 split
 · split
   · exact pl4140OK v (by omega) (by omega)
   · exact pl4152OK v (by omega) (by omega)
 · split
   · exact pl4164OK v (by omega) (by omega)
   · split
     · exact pl4176OK v (by omega) (by omega)
     · exact pl4188OK v (by omega) (by omega)
#print axioms findFYJ69OK
end A344388.FineRun
