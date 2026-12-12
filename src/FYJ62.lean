import FXOwner
import FYG62
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc3720:boundaries 3720 packet3720=true:=by decide +kernel
abbrev pl3720 :=packetLookup 3720 packet3720
theorem pl3720OK (v:ℕ)(lo:3720≤v)(hi:v<3732):authentic v (pl3720 v):=by
  apply packet_auth 3720 _ packetOK3720 bc3720 v lo
  change v<3732
  exact hi
theorem bc3732:boundaries 3732 packet3732=true:=by decide +kernel
abbrev pl3732 :=packetLookup 3732 packet3732
theorem pl3732OK (v:ℕ)(lo:3732≤v)(hi:v<3744):authentic v (pl3732 v):=by
  apply packet_auth 3732 _ packetOK3732 bc3732 v lo
  change v<3744
  exact hi
theorem bc3744:boundaries 3744 packet3744=true:=by decide +kernel
abbrev pl3744 :=packetLookup 3744 packet3744
theorem pl3744OK (v:ℕ)(lo:3744≤v)(hi:v<3756):authentic v (pl3744 v):=by
  apply packet_auth 3744 _ packetOK3744 bc3744 v lo
  change v<3756
  exact hi
theorem bc3756:boundaries 3756 packet3756=true:=by decide +kernel
abbrev pl3756 :=packetLookup 3756 packet3756
theorem pl3756OK (v:ℕ)(lo:3756≤v)(hi:v<3768):authentic v (pl3756 v):=by
  apply packet_auth 3756 _ packetOK3756 bc3756 v lo
  change v<3768
  exact hi
theorem bc3768:boundaries 3768 packet3768=true:=by decide +kernel
abbrev pl3768 :=packetLookup 3768 packet3768
theorem pl3768OK (v:ℕ)(lo:3768≤v)(hi:v<3780):authentic v (pl3768 v):=by
  apply packet_auth 3768 _ packetOK3768 bc3768 v lo
  change v<3780
  exact hi
def findFYJ62 (v:ℕ):Column:=(if v<3744 then (if v<3732 then pl3720 v else pl3732 v) else (if v<3756 then pl3744 v else (if v<3768 then pl3756 v else pl3768 v)))
theorem findFYJ62OK (v:ℕ)(lo:3720≤v)(hi:v<3780):authentic v (findFYJ62 v):=by
 unfold findFYJ62
 split
 · split
   · exact pl3720OK v (by omega) (by omega)
   · exact pl3732OK v (by omega) (by omega)
 · split
   · exact pl3744OK v (by omega) (by omega)
   · split
     · exact pl3756OK v (by omega) (by omega)
     · exact pl3768OK v (by omega) (by omega)
#print axioms findFYJ62OK
end A344388.FineRun
