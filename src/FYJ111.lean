import FXOwner
import FYG111
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4992:boundaries 4992 packet4992=true:=by decide +kernel
abbrev pl4992 :=packetLookup 4992 packet4992
theorem pl4992OK (v:ℕ)(lo:4992≤v)(hi:v<4993):authentic v (pl4992 v):=by
  apply packet_auth 4992 _ packetOK4992 bc4992 v lo
  change v<4993
  exact hi
theorem bc4993:boundaries 4993 packet4993=true:=by decide +kernel
abbrev pl4993 :=packetLookup 4993 packet4993
theorem pl4993OK (v:ℕ)(lo:4993≤v)(hi:v<4994):authentic v (pl4993 v):=by
  apply packet_auth 4993 _ packetOK4993 bc4993 v lo
  change v<4994
  exact hi
theorem bc4994:boundaries 4994 packet4994=true:=by decide +kernel
abbrev pl4994 :=packetLookup 4994 packet4994
theorem pl4994OK (v:ℕ)(lo:4994≤v)(hi:v<4995):authentic v (pl4994 v):=by
  apply packet_auth 4994 _ packetOK4994 bc4994 v lo
  change v<4995
  exact hi
def findFYJ111 (v:ℕ):Column:=(if v<4993 then pl4992 v else (if v<4994 then pl4993 v else pl4994 v))
theorem findFYJ111OK (v:ℕ)(lo:4992≤v)(hi:v<4995):authentic v (findFYJ111 v):=by
 unfold findFYJ111
 split
 · exact pl4992OK v (by omega) (by omega)
 · split
   · exact pl4993OK v (by omega) (by omega)
   · exact pl4994OK v (by omega) (by omega)
#print axioms findFYJ111OK
end A344388.FineRun
