import FXOwner
import FYG18
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc1080:boundaries 1080 packet1080=true:=by decide +kernel
abbrev pl1080 :=packetLookup 1080 packet1080
theorem pl1080OK (v:ℕ)(lo:1080≤v)(hi:v<1092):authentic v (pl1080 v):=by
  apply packet_auth 1080 _ packetOK1080 bc1080 v lo
  change v<1092
  exact hi
theorem bc1092:boundaries 1092 packet1092=true:=by decide +kernel
abbrev pl1092 :=packetLookup 1092 packet1092
theorem pl1092OK (v:ℕ)(lo:1092≤v)(hi:v<1104):authentic v (pl1092 v):=by
  apply packet_auth 1092 _ packetOK1092 bc1092 v lo
  change v<1104
  exact hi
theorem bc1104:boundaries 1104 packet1104=true:=by decide +kernel
abbrev pl1104 :=packetLookup 1104 packet1104
theorem pl1104OK (v:ℕ)(lo:1104≤v)(hi:v<1116):authentic v (pl1104 v):=by
  apply packet_auth 1104 _ packetOK1104 bc1104 v lo
  change v<1116
  exact hi
theorem bc1116:boundaries 1116 packet1116=true:=by decide +kernel
abbrev pl1116 :=packetLookup 1116 packet1116
theorem pl1116OK (v:ℕ)(lo:1116≤v)(hi:v<1128):authentic v (pl1116 v):=by
  apply packet_auth 1116 _ packetOK1116 bc1116 v lo
  change v<1128
  exact hi
theorem bc1128:boundaries 1128 packet1128=true:=by decide +kernel
abbrev pl1128 :=packetLookup 1128 packet1128
theorem pl1128OK (v:ℕ)(lo:1128≤v)(hi:v<1140):authentic v (pl1128 v):=by
  apply packet_auth 1128 _ packetOK1128 bc1128 v lo
  change v<1140
  exact hi
def findFYJ18 (v:ℕ):Column:=(if v<1104 then (if v<1092 then pl1080 v else pl1092 v) else (if v<1116 then pl1104 v else (if v<1128 then pl1116 v else pl1128 v)))
theorem findFYJ18OK (v:ℕ)(lo:1080≤v)(hi:v<1140):authentic v (findFYJ18 v):=by
 unfold findFYJ18
 split
 · split
   · exact pl1080OK v (by omega) (by omega)
   · exact pl1092OK v (by omega) (by omega)
 · split
   · exact pl1104OK v (by omega) (by omega)
   · split
     · exact pl1116OK v (by omega) (by omega)
     · exact pl1128OK v (by omega) (by omega)
#print axioms findFYJ18OK
end A344388.FineRun
