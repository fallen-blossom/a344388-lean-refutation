import FXOwner
import FYG88
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4849:boundaries 4849 packet4849=true:=by decide +kernel
abbrev pl4849 :=packetLookup 4849 packet4849
theorem pl4849OK (v:ℕ)(lo:4849≤v)(hi:v<4853):authentic v (pl4849 v):=by
  apply packet_auth 4849 _ packetOK4849 bc4849 v lo
  change v<4853
  exact hi
theorem bc4853:boundaries 4853 packet4853=true:=by decide +kernel
abbrev pl4853 :=packetLookup 4853 packet4853
theorem pl4853OK (v:ℕ)(lo:4853≤v)(hi:v<4857):authentic v (pl4853 v):=by
  apply packet_auth 4853 _ packetOK4853 bc4853 v lo
  change v<4857
  exact hi
theorem bc4857:boundaries 4857 packet4857=true:=by decide +kernel
abbrev pl4857 :=packetLookup 4857 packet4857
theorem pl4857OK (v:ℕ)(lo:4857≤v)(hi:v<4861):authentic v (pl4857 v):=by
  apply packet_auth 4857 _ packetOK4857 bc4857 v lo
  change v<4861
  exact hi
def findFYJ88 (v:ℕ):Column:=(if v<4853 then pl4849 v else (if v<4857 then pl4853 v else pl4857 v))
theorem findFYJ88OK (v:ℕ)(lo:4849≤v)(hi:v<4861):authentic v (findFYJ88 v):=by
 unfold findFYJ88
 split
 · exact pl4849OK v (by omega) (by omega)
 · split
   · exact pl4853OK v (by omega) (by omega)
   · exact pl4857OK v (by omega) (by omega)
#print axioms findFYJ88OK
end A344388.FineRun
