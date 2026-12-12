import FXOwner
import FYG66
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc3960:boundaries 3960 packet3960=true:=by decide +kernel
abbrev pl3960 :=packetLookup 3960 packet3960
theorem pl3960OK (v:ℕ)(lo:3960≤v)(hi:v<3972):authentic v (pl3960 v):=by
  apply packet_auth 3960 _ packetOK3960 bc3960 v lo
  change v<3972
  exact hi
theorem bc3972:boundaries 3972 packet3972=true:=by decide +kernel
abbrev pl3972 :=packetLookup 3972 packet3972
theorem pl3972OK (v:ℕ)(lo:3972≤v)(hi:v<3984):authentic v (pl3972 v):=by
  apply packet_auth 3972 _ packetOK3972 bc3972 v lo
  change v<3984
  exact hi
theorem bc3984:boundaries 3984 packet3984=true:=by decide +kernel
abbrev pl3984 :=packetLookup 3984 packet3984
theorem pl3984OK (v:ℕ)(lo:3984≤v)(hi:v<3996):authentic v (pl3984 v):=by
  apply packet_auth 3984 _ packetOK3984 bc3984 v lo
  change v<3996
  exact hi
theorem bc3996:boundaries 3996 packet3996=true:=by decide +kernel
abbrev pl3996 :=packetLookup 3996 packet3996
theorem pl3996OK (v:ℕ)(lo:3996≤v)(hi:v<4008):authentic v (pl3996 v):=by
  apply packet_auth 3996 _ packetOK3996 bc3996 v lo
  change v<4008
  exact hi
theorem bc4008:boundaries 4008 packet4008=true:=by decide +kernel
abbrev pl4008 :=packetLookup 4008 packet4008
theorem pl4008OK (v:ℕ)(lo:4008≤v)(hi:v<4020):authentic v (pl4008 v):=by
  apply packet_auth 4008 _ packetOK4008 bc4008 v lo
  change v<4020
  exact hi
def findFYJ66 (v:ℕ):Column:=(if v<3984 then (if v<3972 then pl3960 v else pl3972 v) else (if v<3996 then pl3984 v else (if v<4008 then pl3996 v else pl4008 v)))
theorem findFYJ66OK (v:ℕ)(lo:3960≤v)(hi:v<4020):authentic v (findFYJ66 v):=by
 unfold findFYJ66
 split
 · split
   · exact pl3960OK v (by omega) (by omega)
   · exact pl3972OK v (by omega) (by omega)
 · split
   · exact pl3984OK v (by omega) (by omega)
   · split
     · exact pl3996OK v (by omega) (by omega)
     · exact pl4008OK v (by omega) (by omega)
#print axioms findFYJ66OK
end A344388.FineRun
