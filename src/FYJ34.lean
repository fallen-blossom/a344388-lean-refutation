import FXOwner
import FYG34
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc2040:boundaries 2040 packet2040=true:=by decide +kernel
abbrev pl2040 :=packetLookup 2040 packet2040
theorem pl2040OK (v:ℕ)(lo:2040≤v)(hi:v<2052):authentic v (pl2040 v):=by
  apply packet_auth 2040 _ packetOK2040 bc2040 v lo
  change v<2052
  exact hi
theorem bc2052:boundaries 2052 packet2052=true:=by decide +kernel
abbrev pl2052 :=packetLookup 2052 packet2052
theorem pl2052OK (v:ℕ)(lo:2052≤v)(hi:v<2064):authentic v (pl2052 v):=by
  apply packet_auth 2052 _ packetOK2052 bc2052 v lo
  change v<2064
  exact hi
theorem bc2064:boundaries 2064 packet2064=true:=by decide +kernel
abbrev pl2064 :=packetLookup 2064 packet2064
theorem pl2064OK (v:ℕ)(lo:2064≤v)(hi:v<2076):authentic v (pl2064 v):=by
  apply packet_auth 2064 _ packetOK2064 bc2064 v lo
  change v<2076
  exact hi
theorem bc2076:boundaries 2076 packet2076=true:=by decide +kernel
abbrev pl2076 :=packetLookup 2076 packet2076
theorem pl2076OK (v:ℕ)(lo:2076≤v)(hi:v<2088):authentic v (pl2076 v):=by
  apply packet_auth 2076 _ packetOK2076 bc2076 v lo
  change v<2088
  exact hi
theorem bc2088:boundaries 2088 packet2088=true:=by decide +kernel
abbrev pl2088 :=packetLookup 2088 packet2088
theorem pl2088OK (v:ℕ)(lo:2088≤v)(hi:v<2100):authentic v (pl2088 v):=by
  apply packet_auth 2088 _ packetOK2088 bc2088 v lo
  change v<2100
  exact hi
def findFYJ34 (v:ℕ):Column:=(if v<2064 then (if v<2052 then pl2040 v else pl2052 v) else (if v<2076 then pl2064 v else (if v<2088 then pl2076 v else pl2088 v)))
theorem findFYJ34OK (v:ℕ)(lo:2040≤v)(hi:v<2100):authentic v (findFYJ34 v):=by
 unfold findFYJ34
 split
 · split
   · exact pl2040OK v (by omega) (by omega)
   · exact pl2052OK v (by omega) (by omega)
 · split
   · exact pl2064OK v (by omega) (by omega)
   · split
     · exact pl2076OK v (by omega) (by omega)
     · exact pl2088OK v (by omega) (by omega)
#print axioms findFYJ34OK
end A344388.FineRun
