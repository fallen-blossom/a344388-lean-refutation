import FXOwner
import FYG1
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc60:boundaries 60 packet60=true:=by decide +kernel
abbrev pl60 :=packetLookup 60 packet60
theorem pl60OK (v:ℕ)(lo:60≤v)(hi:v<72):authentic v (pl60 v):=by
  apply packet_auth 60 _ packetOK60 bc60 v lo
  change v<72
  exact hi
theorem bc72:boundaries 72 packet72=true:=by decide +kernel
abbrev pl72 :=packetLookup 72 packet72
theorem pl72OK (v:ℕ)(lo:72≤v)(hi:v<84):authentic v (pl72 v):=by
  apply packet_auth 72 _ packetOK72 bc72 v lo
  change v<84
  exact hi
theorem bc84:boundaries 84 packet84=true:=by decide +kernel
abbrev pl84 :=packetLookup 84 packet84
theorem pl84OK (v:ℕ)(lo:84≤v)(hi:v<96):authentic v (pl84 v):=by
  apply packet_auth 84 _ packetOK84 bc84 v lo
  change v<96
  exact hi
theorem bc96:boundaries 96 packet96=true:=by decide +kernel
abbrev pl96 :=packetLookup 96 packet96
theorem pl96OK (v:ℕ)(lo:96≤v)(hi:v<108):authentic v (pl96 v):=by
  apply packet_auth 96 _ packetOK96 bc96 v lo
  change v<108
  exact hi
theorem bc108:boundaries 108 packet108=true:=by decide +kernel
abbrev pl108 :=packetLookup 108 packet108
theorem pl108OK (v:ℕ)(lo:108≤v)(hi:v<120):authentic v (pl108 v):=by
  apply packet_auth 108 _ packetOK108 bc108 v lo
  change v<120
  exact hi
def findFYJ1 (v:ℕ):Column:=(if v<84 then (if v<72 then pl60 v else pl72 v) else (if v<96 then pl84 v else (if v<108 then pl96 v else pl108 v)))
theorem findFYJ1OK (v:ℕ)(lo:60≤v)(hi:v<120):authentic v (findFYJ1 v):=by
 unfold findFYJ1
 split
 · split
   · exact pl60OK v (by omega) (by omega)
   · exact pl72OK v (by omega) (by omega)
 · split
   · exact pl84OK v (by omega) (by omega)
   · split
     · exact pl96OK v (by omega) (by omega)
     · exact pl108OK v (by omega) (by omega)
#print axioms findFYJ1OK
end A344388.FineRun
