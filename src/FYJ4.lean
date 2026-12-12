import FXOwner
import FYG4
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc240:boundaries 240 packet240=true:=by decide +kernel
abbrev pl240 :=packetLookup 240 packet240
theorem pl240OK (v:ℕ)(lo:240≤v)(hi:v<252):authentic v (pl240 v):=by
  apply packet_auth 240 _ packetOK240 bc240 v lo
  change v<252
  exact hi
theorem bc252:boundaries 252 packet252=true:=by decide +kernel
abbrev pl252 :=packetLookup 252 packet252
theorem pl252OK (v:ℕ)(lo:252≤v)(hi:v<264):authentic v (pl252 v):=by
  apply packet_auth 252 _ packetOK252 bc252 v lo
  change v<264
  exact hi
theorem bc264:boundaries 264 packet264=true:=by decide +kernel
abbrev pl264 :=packetLookup 264 packet264
theorem pl264OK (v:ℕ)(lo:264≤v)(hi:v<276):authentic v (pl264 v):=by
  apply packet_auth 264 _ packetOK264 bc264 v lo
  change v<276
  exact hi
theorem bc276:boundaries 276 packet276=true:=by decide +kernel
abbrev pl276 :=packetLookup 276 packet276
theorem pl276OK (v:ℕ)(lo:276≤v)(hi:v<288):authentic v (pl276 v):=by
  apply packet_auth 276 _ packetOK276 bc276 v lo
  change v<288
  exact hi
theorem bc288:boundaries 288 packet288=true:=by decide +kernel
abbrev pl288 :=packetLookup 288 packet288
theorem pl288OK (v:ℕ)(lo:288≤v)(hi:v<300):authentic v (pl288 v):=by
  apply packet_auth 288 _ packetOK288 bc288 v lo
  change v<300
  exact hi
def findFYJ4 (v:ℕ):Column:=(if v<264 then (if v<252 then pl240 v else pl252 v) else (if v<276 then pl264 v else (if v<288 then pl276 v else pl288 v)))
theorem findFYJ4OK (v:ℕ)(lo:240≤v)(hi:v<300):authentic v (findFYJ4 v):=by
 unfold findFYJ4
 split
 · split
   · exact pl240OK v (by omega) (by omega)
   · exact pl252OK v (by omega) (by omega)
 · split
   · exact pl264OK v (by omega) (by omega)
   · split
     · exact pl276OK v (by omega) (by omega)
     · exact pl288OK v (by omega) (by omega)
#print axioms findFYJ4OK
end A344388.FineRun
