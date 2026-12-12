import FXOwner
import FYG3
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc180:boundaries 180 packet180=true:=by decide +kernel
abbrev pl180 :=packetLookup 180 packet180
theorem pl180OK (v:ℕ)(lo:180≤v)(hi:v<192):authentic v (pl180 v):=by
  apply packet_auth 180 _ packetOK180 bc180 v lo
  change v<192
  exact hi
theorem bc192:boundaries 192 packet192=true:=by decide +kernel
abbrev pl192 :=packetLookup 192 packet192
theorem pl192OK (v:ℕ)(lo:192≤v)(hi:v<204):authentic v (pl192 v):=by
  apply packet_auth 192 _ packetOK192 bc192 v lo
  change v<204
  exact hi
theorem bc204:boundaries 204 packet204=true:=by decide +kernel
abbrev pl204 :=packetLookup 204 packet204
theorem pl204OK (v:ℕ)(lo:204≤v)(hi:v<216):authentic v (pl204 v):=by
  apply packet_auth 204 _ packetOK204 bc204 v lo
  change v<216
  exact hi
theorem bc216:boundaries 216 packet216=true:=by decide +kernel
abbrev pl216 :=packetLookup 216 packet216
theorem pl216OK (v:ℕ)(lo:216≤v)(hi:v<228):authentic v (pl216 v):=by
  apply packet_auth 216 _ packetOK216 bc216 v lo
  change v<228
  exact hi
theorem bc228:boundaries 228 packet228=true:=by decide +kernel
abbrev pl228 :=packetLookup 228 packet228
theorem pl228OK (v:ℕ)(lo:228≤v)(hi:v<240):authentic v (pl228 v):=by
  apply packet_auth 228 _ packetOK228 bc228 v lo
  change v<240
  exact hi
def findFYJ3 (v:ℕ):Column:=(if v<204 then (if v<192 then pl180 v else pl192 v) else (if v<216 then pl204 v else (if v<228 then pl216 v else pl228 v)))
theorem findFYJ3OK (v:ℕ)(lo:180≤v)(hi:v<240):authentic v (findFYJ3 v):=by
 unfold findFYJ3
 split
 · split
   · exact pl180OK v (by omega) (by omega)
   · exact pl192OK v (by omega) (by omega)
 · split
   · exact pl204OK v (by omega) (by omega)
   · split
     · exact pl216OK v (by omega) (by omega)
     · exact pl228OK v (by omega) (by omega)
#print axioms findFYJ3OK
end A344388.FineRun
