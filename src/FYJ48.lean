import FXOwner
import FYG48
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc2880:boundaries 2880 packet2880=true:=by decide +kernel
abbrev pl2880 :=packetLookup 2880 packet2880
theorem pl2880OK (v:ℕ)(lo:2880≤v)(hi:v<2892):authentic v (pl2880 v):=by
  apply packet_auth 2880 _ packetOK2880 bc2880 v lo
  change v<2892
  exact hi
theorem bc2892:boundaries 2892 packet2892=true:=by decide +kernel
abbrev pl2892 :=packetLookup 2892 packet2892
theorem pl2892OK (v:ℕ)(lo:2892≤v)(hi:v<2904):authentic v (pl2892 v):=by
  apply packet_auth 2892 _ packetOK2892 bc2892 v lo
  change v<2904
  exact hi
theorem bc2904:boundaries 2904 packet2904=true:=by decide +kernel
abbrev pl2904 :=packetLookup 2904 packet2904
theorem pl2904OK (v:ℕ)(lo:2904≤v)(hi:v<2916):authentic v (pl2904 v):=by
  apply packet_auth 2904 _ packetOK2904 bc2904 v lo
  change v<2916
  exact hi
theorem bc2916:boundaries 2916 packet2916=true:=by decide +kernel
abbrev pl2916 :=packetLookup 2916 packet2916
theorem pl2916OK (v:ℕ)(lo:2916≤v)(hi:v<2928):authentic v (pl2916 v):=by
  apply packet_auth 2916 _ packetOK2916 bc2916 v lo
  change v<2928
  exact hi
theorem bc2928:boundaries 2928 packet2928=true:=by decide +kernel
abbrev pl2928 :=packetLookup 2928 packet2928
theorem pl2928OK (v:ℕ)(lo:2928≤v)(hi:v<2940):authentic v (pl2928 v):=by
  apply packet_auth 2928 _ packetOK2928 bc2928 v lo
  change v<2940
  exact hi
def findFYJ48 (v:ℕ):Column:=(if v<2904 then (if v<2892 then pl2880 v else pl2892 v) else (if v<2916 then pl2904 v else (if v<2928 then pl2916 v else pl2928 v)))
theorem findFYJ48OK (v:ℕ)(lo:2880≤v)(hi:v<2940):authentic v (findFYJ48 v):=by
 unfold findFYJ48
 split
 · split
   · exact pl2880OK v (by omega) (by omega)
   · exact pl2892OK v (by omega) (by omega)
 · split
   · exact pl2904OK v (by omega) (by omega)
   · split
     · exact pl2916OK v (by omega) (by omega)
     · exact pl2928OK v (by omega) (by omega)
#print axioms findFYJ48OK
end A344388.FineRun
