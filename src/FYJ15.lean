import FXOwner
import FYG15
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc900:boundaries 900 packet900=true:=by decide +kernel
abbrev pl900 :=packetLookup 900 packet900
theorem pl900OK (v:ℕ)(lo:900≤v)(hi:v<912):authentic v (pl900 v):=by
  apply packet_auth 900 _ packetOK900 bc900 v lo
  change v<912
  exact hi
theorem bc912:boundaries 912 packet912=true:=by decide +kernel
abbrev pl912 :=packetLookup 912 packet912
theorem pl912OK (v:ℕ)(lo:912≤v)(hi:v<924):authentic v (pl912 v):=by
  apply packet_auth 912 _ packetOK912 bc912 v lo
  change v<924
  exact hi
theorem bc924:boundaries 924 packet924=true:=by decide +kernel
abbrev pl924 :=packetLookup 924 packet924
theorem pl924OK (v:ℕ)(lo:924≤v)(hi:v<936):authentic v (pl924 v):=by
  apply packet_auth 924 _ packetOK924 bc924 v lo
  change v<936
  exact hi
theorem bc936:boundaries 936 packet936=true:=by decide +kernel
abbrev pl936 :=packetLookup 936 packet936
theorem pl936OK (v:ℕ)(lo:936≤v)(hi:v<948):authentic v (pl936 v):=by
  apply packet_auth 936 _ packetOK936 bc936 v lo
  change v<948
  exact hi
theorem bc948:boundaries 948 packet948=true:=by decide +kernel
abbrev pl948 :=packetLookup 948 packet948
theorem pl948OK (v:ℕ)(lo:948≤v)(hi:v<960):authentic v (pl948 v):=by
  apply packet_auth 948 _ packetOK948 bc948 v lo
  change v<960
  exact hi
def findFYJ15 (v:ℕ):Column:=(if v<924 then (if v<912 then pl900 v else pl912 v) else (if v<936 then pl924 v else (if v<948 then pl936 v else pl948 v)))
theorem findFYJ15OK (v:ℕ)(lo:900≤v)(hi:v<960):authentic v (findFYJ15 v):=by
 unfold findFYJ15
 split
 · split
   · exact pl900OK v (by omega) (by omega)
   · exact pl912OK v (by omega) (by omega)
 · split
   · exact pl924OK v (by omega) (by omega)
   · split
     · exact pl936OK v (by omega) (by omega)
     · exact pl948OK v (by omega) (by omega)
#print axioms findFYJ15OK
end A344388.FineRun
