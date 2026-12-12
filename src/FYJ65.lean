import FXOwner
import FYG65
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc3900:boundaries 3900 packet3900=true:=by decide +kernel
abbrev pl3900 :=packetLookup 3900 packet3900
theorem pl3900OK (v:ℕ)(lo:3900≤v)(hi:v<3912):authentic v (pl3900 v):=by
  apply packet_auth 3900 _ packetOK3900 bc3900 v lo
  change v<3912
  exact hi
theorem bc3912:boundaries 3912 packet3912=true:=by decide +kernel
abbrev pl3912 :=packetLookup 3912 packet3912
theorem pl3912OK (v:ℕ)(lo:3912≤v)(hi:v<3924):authentic v (pl3912 v):=by
  apply packet_auth 3912 _ packetOK3912 bc3912 v lo
  change v<3924
  exact hi
theorem bc3924:boundaries 3924 packet3924=true:=by decide +kernel
abbrev pl3924 :=packetLookup 3924 packet3924
theorem pl3924OK (v:ℕ)(lo:3924≤v)(hi:v<3936):authentic v (pl3924 v):=by
  apply packet_auth 3924 _ packetOK3924 bc3924 v lo
  change v<3936
  exact hi
theorem bc3936:boundaries 3936 packet3936=true:=by decide +kernel
abbrev pl3936 :=packetLookup 3936 packet3936
theorem pl3936OK (v:ℕ)(lo:3936≤v)(hi:v<3948):authentic v (pl3936 v):=by
  apply packet_auth 3936 _ packetOK3936 bc3936 v lo
  change v<3948
  exact hi
theorem bc3948:boundaries 3948 packet3948=true:=by decide +kernel
abbrev pl3948 :=packetLookup 3948 packet3948
theorem pl3948OK (v:ℕ)(lo:3948≤v)(hi:v<3960):authentic v (pl3948 v):=by
  apply packet_auth 3948 _ packetOK3948 bc3948 v lo
  change v<3960
  exact hi
def findFYJ65 (v:ℕ):Column:=(if v<3924 then (if v<3912 then pl3900 v else pl3912 v) else (if v<3936 then pl3924 v else (if v<3948 then pl3936 v else pl3948 v)))
theorem findFYJ65OK (v:ℕ)(lo:3900≤v)(hi:v<3960):authentic v (findFYJ65 v):=by
 unfold findFYJ65
 split
 · split
   · exact pl3900OK v (by omega) (by omega)
   · exact pl3912OK v (by omega) (by omega)
 · split
   · exact pl3924OK v (by omega) (by omega)
   · split
     · exact pl3936OK v (by omega) (by omega)
     · exact pl3948OK v (by omega) (by omega)
#print axioms findFYJ65OK
end A344388.FineRun
