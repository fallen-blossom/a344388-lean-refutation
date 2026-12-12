import FXOwner
import FYG116
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc5007:boundaries 5007 packet5007=true:=by decide +kernel
abbrev pl5007 :=packetLookup 5007 packet5007
theorem pl5007OK (v:ℕ)(lo:5007≤v)(hi:v<5008):authentic v (pl5007 v):=by
  apply packet_auth 5007 _ packetOK5007 bc5007 v lo
  change v<5008
  exact hi
theorem bc5008:boundaries 5008 packet5008=true:=by decide +kernel
abbrev pl5008 :=packetLookup 5008 packet5008
theorem pl5008OK (v:ℕ)(lo:5008≤v)(hi:v<5009):authentic v (pl5008 v):=by
  apply packet_auth 5008 _ packetOK5008 bc5008 v lo
  change v<5009
  exact hi
theorem bc5009:boundaries 5009 packet5009=true:=by decide +kernel
abbrev pl5009 :=packetLookup 5009 packet5009
theorem pl5009OK (v:ℕ)(lo:5009≤v)(hi:v<5010):authentic v (pl5009 v):=by
  apply packet_auth 5009 _ packetOK5009 bc5009 v lo
  change v<5010
  exact hi
theorem bc5010:boundaries 5010 packet5010=true:=by decide +kernel
abbrev pl5010 :=packetLookup 5010 packet5010
theorem pl5010OK (v:ℕ)(lo:5010≤v)(hi:v<5012):authentic v (pl5010 v):=by
  apply packet_auth 5010 _ packetOK5010 bc5010 v lo
  change v<5012
  exact hi
def findFYJ116 (v:ℕ):Column:=(if v<5009 then (if v<5008 then pl5007 v else pl5008 v) else (if v<5010 then pl5009 v else pl5010 v))
theorem findFYJ116OK (v:ℕ)(lo:5007≤v)(hi:v<5012):authentic v (findFYJ116 v):=by
 unfold findFYJ116
 split
 · split
   · exact pl5007OK v (by omega) (by omega)
   · exact pl5008OK v (by omega) (by omega)
 · split
   · exact pl5009OK v (by omega) (by omega)
   · exact pl5010OK v (by omega) (by omega)
#print axioms findFYJ116OK
end A344388.FineRun
