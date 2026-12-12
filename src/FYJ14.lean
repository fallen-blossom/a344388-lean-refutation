import FXOwner
import FYG14
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc840:boundaries 840 packet840=true:=by decide +kernel
abbrev pl840 :=packetLookup 840 packet840
theorem pl840OK (v:ℕ)(lo:840≤v)(hi:v<852):authentic v (pl840 v):=by
  apply packet_auth 840 _ packetOK840 bc840 v lo
  change v<852
  exact hi
theorem bc852:boundaries 852 packet852=true:=by decide +kernel
abbrev pl852 :=packetLookup 852 packet852
theorem pl852OK (v:ℕ)(lo:852≤v)(hi:v<864):authentic v (pl852 v):=by
  apply packet_auth 852 _ packetOK852 bc852 v lo
  change v<864
  exact hi
theorem bc864:boundaries 864 packet864=true:=by decide +kernel
abbrev pl864 :=packetLookup 864 packet864
theorem pl864OK (v:ℕ)(lo:864≤v)(hi:v<876):authentic v (pl864 v):=by
  apply packet_auth 864 _ packetOK864 bc864 v lo
  change v<876
  exact hi
theorem bc876:boundaries 876 packet876=true:=by decide +kernel
abbrev pl876 :=packetLookup 876 packet876
theorem pl876OK (v:ℕ)(lo:876≤v)(hi:v<888):authentic v (pl876 v):=by
  apply packet_auth 876 _ packetOK876 bc876 v lo
  change v<888
  exact hi
theorem bc888:boundaries 888 packet888=true:=by decide +kernel
abbrev pl888 :=packetLookup 888 packet888
theorem pl888OK (v:ℕ)(lo:888≤v)(hi:v<900):authentic v (pl888 v):=by
  apply packet_auth 888 _ packetOK888 bc888 v lo
  change v<900
  exact hi
def findFYJ14 (v:ℕ):Column:=(if v<864 then (if v<852 then pl840 v else pl852 v) else (if v<876 then pl864 v else (if v<888 then pl876 v else pl888 v)))
theorem findFYJ14OK (v:ℕ)(lo:840≤v)(hi:v<900):authentic v (findFYJ14 v):=by
 unfold findFYJ14
 split
 · split
   · exact pl840OK v (by omega) (by omega)
   · exact pl852OK v (by omega) (by omega)
 · split
   · exact pl864OK v (by omega) (by omega)
   · split
     · exact pl876OK v (by omega) (by omega)
     · exact pl888OK v (by omega) (by omega)
#print axioms findFYJ14OK
end A344388.FineRun
