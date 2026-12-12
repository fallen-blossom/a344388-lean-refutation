import FXOwner
import FYG33
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc1980:boundaries 1980 packet1980=true:=by decide +kernel
abbrev pl1980 :=packetLookup 1980 packet1980
theorem pl1980OK (v:ℕ)(lo:1980≤v)(hi:v<1992):authentic v (pl1980 v):=by
  apply packet_auth 1980 _ packetOK1980 bc1980 v lo
  change v<1992
  exact hi
theorem bc1992:boundaries 1992 packet1992=true:=by decide +kernel
abbrev pl1992 :=packetLookup 1992 packet1992
theorem pl1992OK (v:ℕ)(lo:1992≤v)(hi:v<2004):authentic v (pl1992 v):=by
  apply packet_auth 1992 _ packetOK1992 bc1992 v lo
  change v<2004
  exact hi
theorem bc2004:boundaries 2004 packet2004=true:=by decide +kernel
abbrev pl2004 :=packetLookup 2004 packet2004
theorem pl2004OK (v:ℕ)(lo:2004≤v)(hi:v<2016):authentic v (pl2004 v):=by
  apply packet_auth 2004 _ packetOK2004 bc2004 v lo
  change v<2016
  exact hi
theorem bc2016:boundaries 2016 packet2016=true:=by decide +kernel
abbrev pl2016 :=packetLookup 2016 packet2016
theorem pl2016OK (v:ℕ)(lo:2016≤v)(hi:v<2028):authentic v (pl2016 v):=by
  apply packet_auth 2016 _ packetOK2016 bc2016 v lo
  change v<2028
  exact hi
theorem bc2028:boundaries 2028 packet2028=true:=by decide +kernel
abbrev pl2028 :=packetLookup 2028 packet2028
theorem pl2028OK (v:ℕ)(lo:2028≤v)(hi:v<2040):authentic v (pl2028 v):=by
  apply packet_auth 2028 _ packetOK2028 bc2028 v lo
  change v<2040
  exact hi
def findFYJ33 (v:ℕ):Column:=(if v<2004 then (if v<1992 then pl1980 v else pl1992 v) else (if v<2016 then pl2004 v else (if v<2028 then pl2016 v else pl2028 v)))
theorem findFYJ33OK (v:ℕ)(lo:1980≤v)(hi:v<2040):authentic v (findFYJ33 v):=by
 unfold findFYJ33
 split
 · split
   · exact pl1980OK v (by omega) (by omega)
   · exact pl1992OK v (by omega) (by omega)
 · split
   · exact pl2004OK v (by omega) (by omega)
   · split
     · exact pl2016OK v (by omega) (by omega)
     · exact pl2028OK v (by omega) (by omega)
#print axioms findFYJ33OK
end A344388.FineRun
