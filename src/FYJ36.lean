import FXOwner
import FYG36
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc2160:boundaries 2160 packet2160=true:=by decide +kernel
abbrev pl2160 :=packetLookup 2160 packet2160
theorem pl2160OK (v:ℕ)(lo:2160≤v)(hi:v<2172):authentic v (pl2160 v):=by
  apply packet_auth 2160 _ packetOK2160 bc2160 v lo
  change v<2172
  exact hi
theorem bc2172:boundaries 2172 packet2172=true:=by decide +kernel
abbrev pl2172 :=packetLookup 2172 packet2172
theorem pl2172OK (v:ℕ)(lo:2172≤v)(hi:v<2184):authentic v (pl2172 v):=by
  apply packet_auth 2172 _ packetOK2172 bc2172 v lo
  change v<2184
  exact hi
theorem bc2184:boundaries 2184 packet2184=true:=by decide +kernel
abbrev pl2184 :=packetLookup 2184 packet2184
theorem pl2184OK (v:ℕ)(lo:2184≤v)(hi:v<2196):authentic v (pl2184 v):=by
  apply packet_auth 2184 _ packetOK2184 bc2184 v lo
  change v<2196
  exact hi
theorem bc2196:boundaries 2196 packet2196=true:=by decide +kernel
abbrev pl2196 :=packetLookup 2196 packet2196
theorem pl2196OK (v:ℕ)(lo:2196≤v)(hi:v<2208):authentic v (pl2196 v):=by
  apply packet_auth 2196 _ packetOK2196 bc2196 v lo
  change v<2208
  exact hi
theorem bc2208:boundaries 2208 packet2208=true:=by decide +kernel
abbrev pl2208 :=packetLookup 2208 packet2208
theorem pl2208OK (v:ℕ)(lo:2208≤v)(hi:v<2220):authentic v (pl2208 v):=by
  apply packet_auth 2208 _ packetOK2208 bc2208 v lo
  change v<2220
  exact hi
def findFYJ36 (v:ℕ):Column:=(if v<2184 then (if v<2172 then pl2160 v else pl2172 v) else (if v<2196 then pl2184 v else (if v<2208 then pl2196 v else pl2208 v)))
theorem findFYJ36OK (v:ℕ)(lo:2160≤v)(hi:v<2220):authentic v (findFYJ36 v):=by
 unfold findFYJ36
 split
 · split
   · exact pl2160OK v (by omega) (by omega)
   · exact pl2172OK v (by omega) (by omega)
 · split
   · exact pl2184OK v (by omega) (by omega)
   · split
     · exact pl2196OK v (by omega) (by omega)
     · exact pl2208OK v (by omega) (by omega)
#print axioms findFYJ36OK
end A344388.FineRun
