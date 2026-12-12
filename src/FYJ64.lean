import FXOwner
import FYG64
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc3840:boundaries 3840 packet3840=true:=by decide +kernel
abbrev pl3840 :=packetLookup 3840 packet3840
theorem pl3840OK (v:ℕ)(lo:3840≤v)(hi:v<3852):authentic v (pl3840 v):=by
  apply packet_auth 3840 _ packetOK3840 bc3840 v lo
  change v<3852
  exact hi
theorem bc3852:boundaries 3852 packet3852=true:=by decide +kernel
abbrev pl3852 :=packetLookup 3852 packet3852
theorem pl3852OK (v:ℕ)(lo:3852≤v)(hi:v<3864):authentic v (pl3852 v):=by
  apply packet_auth 3852 _ packetOK3852 bc3852 v lo
  change v<3864
  exact hi
theorem bc3864:boundaries 3864 packet3864=true:=by decide +kernel
abbrev pl3864 :=packetLookup 3864 packet3864
theorem pl3864OK (v:ℕ)(lo:3864≤v)(hi:v<3876):authentic v (pl3864 v):=by
  apply packet_auth 3864 _ packetOK3864 bc3864 v lo
  change v<3876
  exact hi
theorem bc3876:boundaries 3876 packet3876=true:=by decide +kernel
abbrev pl3876 :=packetLookup 3876 packet3876
theorem pl3876OK (v:ℕ)(lo:3876≤v)(hi:v<3888):authentic v (pl3876 v):=by
  apply packet_auth 3876 _ packetOK3876 bc3876 v lo
  change v<3888
  exact hi
theorem bc3888:boundaries 3888 packet3888=true:=by decide +kernel
abbrev pl3888 :=packetLookup 3888 packet3888
theorem pl3888OK (v:ℕ)(lo:3888≤v)(hi:v<3900):authentic v (pl3888 v):=by
  apply packet_auth 3888 _ packetOK3888 bc3888 v lo
  change v<3900
  exact hi
def findFYJ64 (v:ℕ):Column:=(if v<3864 then (if v<3852 then pl3840 v else pl3852 v) else (if v<3876 then pl3864 v else (if v<3888 then pl3876 v else pl3888 v)))
theorem findFYJ64OK (v:ℕ)(lo:3840≤v)(hi:v<3900):authentic v (findFYJ64 v):=by
 unfold findFYJ64
 split
 · split
   · exact pl3840OK v (by omega) (by omega)
   · exact pl3852OK v (by omega) (by omega)
 · split
   · exact pl3864OK v (by omega) (by omega)
   · split
     · exact pl3876OK v (by omega) (by omega)
     · exact pl3888OK v (by omega) (by omega)
#print axioms findFYJ64OK
end A344388.FineRun
