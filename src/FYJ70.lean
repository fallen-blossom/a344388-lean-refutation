import FXOwner
import FYG70
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4200:boundaries 4200 packet4200=true:=by decide +kernel
abbrev pl4200 :=packetLookup 4200 packet4200
theorem pl4200OK (v:ℕ)(lo:4200≤v)(hi:v<4212):authentic v (pl4200 v):=by
  apply packet_auth 4200 _ packetOK4200 bc4200 v lo
  change v<4212
  exact hi
theorem bc4212:boundaries 4212 packet4212=true:=by decide +kernel
abbrev pl4212 :=packetLookup 4212 packet4212
theorem pl4212OK (v:ℕ)(lo:4212≤v)(hi:v<4224):authentic v (pl4212 v):=by
  apply packet_auth 4212 _ packetOK4212 bc4212 v lo
  change v<4224
  exact hi
theorem bc4224:boundaries 4224 packet4224=true:=by decide +kernel
abbrev pl4224 :=packetLookup 4224 packet4224
theorem pl4224OK (v:ℕ)(lo:4224≤v)(hi:v<4236):authentic v (pl4224 v):=by
  apply packet_auth 4224 _ packetOK4224 bc4224 v lo
  change v<4236
  exact hi
theorem bc4236:boundaries 4236 packet4236=true:=by decide +kernel
abbrev pl4236 :=packetLookup 4236 packet4236
theorem pl4236OK (v:ℕ)(lo:4236≤v)(hi:v<4248):authentic v (pl4236 v):=by
  apply packet_auth 4236 _ packetOK4236 bc4236 v lo
  change v<4248
  exact hi
theorem bc4248:boundaries 4248 packet4248=true:=by decide +kernel
abbrev pl4248 :=packetLookup 4248 packet4248
theorem pl4248OK (v:ℕ)(lo:4248≤v)(hi:v<4260):authentic v (pl4248 v):=by
  apply packet_auth 4248 _ packetOK4248 bc4248 v lo
  change v<4260
  exact hi
def findFYJ70 (v:ℕ):Column:=(if v<4224 then (if v<4212 then pl4200 v else pl4212 v) else (if v<4236 then pl4224 v else (if v<4248 then pl4236 v else pl4248 v)))
theorem findFYJ70OK (v:ℕ)(lo:4200≤v)(hi:v<4260):authentic v (findFYJ70 v):=by
 unfold findFYJ70
 split
 · split
   · exact pl4200OK v (by omega) (by omega)
   · exact pl4212OK v (by omega) (by omega)
 · split
   · exact pl4224OK v (by omega) (by omega)
   · split
     · exact pl4236OK v (by omega) (by omega)
     · exact pl4248OK v (by omega) (by omega)
#print axioms findFYJ70OK
end A344388.FineRun
