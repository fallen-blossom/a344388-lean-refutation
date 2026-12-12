import FXOwner
import FYG42
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc2520:boundaries 2520 packet2520=true:=by decide +kernel
abbrev pl2520 :=packetLookup 2520 packet2520
theorem pl2520OK (v:ℕ)(lo:2520≤v)(hi:v<2532):authentic v (pl2520 v):=by
  apply packet_auth 2520 _ packetOK2520 bc2520 v lo
  change v<2532
  exact hi
theorem bc2532:boundaries 2532 packet2532=true:=by decide +kernel
abbrev pl2532 :=packetLookup 2532 packet2532
theorem pl2532OK (v:ℕ)(lo:2532≤v)(hi:v<2544):authentic v (pl2532 v):=by
  apply packet_auth 2532 _ packetOK2532 bc2532 v lo
  change v<2544
  exact hi
theorem bc2544:boundaries 2544 packet2544=true:=by decide +kernel
abbrev pl2544 :=packetLookup 2544 packet2544
theorem pl2544OK (v:ℕ)(lo:2544≤v)(hi:v<2556):authentic v (pl2544 v):=by
  apply packet_auth 2544 _ packetOK2544 bc2544 v lo
  change v<2556
  exact hi
theorem bc2556:boundaries 2556 packet2556=true:=by decide +kernel
abbrev pl2556 :=packetLookup 2556 packet2556
theorem pl2556OK (v:ℕ)(lo:2556≤v)(hi:v<2568):authentic v (pl2556 v):=by
  apply packet_auth 2556 _ packetOK2556 bc2556 v lo
  change v<2568
  exact hi
theorem bc2568:boundaries 2568 packet2568=true:=by decide +kernel
abbrev pl2568 :=packetLookup 2568 packet2568
theorem pl2568OK (v:ℕ)(lo:2568≤v)(hi:v<2580):authentic v (pl2568 v):=by
  apply packet_auth 2568 _ packetOK2568 bc2568 v lo
  change v<2580
  exact hi
def findFYJ42 (v:ℕ):Column:=(if v<2544 then (if v<2532 then pl2520 v else pl2532 v) else (if v<2556 then pl2544 v else (if v<2568 then pl2556 v else pl2568 v)))
theorem findFYJ42OK (v:ℕ)(lo:2520≤v)(hi:v<2580):authentic v (findFYJ42 v):=by
 unfold findFYJ42
 split
 · split
   · exact pl2520OK v (by omega) (by omega)
   · exact pl2532OK v (by omega) (by omega)
 · split
   · exact pl2544OK v (by omega) (by omega)
   · split
     · exact pl2556OK v (by omega) (by omega)
     · exact pl2568OK v (by omega) (by omega)
#print axioms findFYJ42OK
end A344388.FineRun
