import FXOwner
import FYG68
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4080:boundaries 4080 packet4080=true:=by decide +kernel
abbrev pl4080 :=packetLookup 4080 packet4080
theorem pl4080OK (v:ℕ)(lo:4080≤v)(hi:v<4092):authentic v (pl4080 v):=by
  apply packet_auth 4080 _ packetOK4080 bc4080 v lo
  change v<4092
  exact hi
theorem bc4092:boundaries 4092 packet4092=true:=by decide +kernel
abbrev pl4092 :=packetLookup 4092 packet4092
theorem pl4092OK (v:ℕ)(lo:4092≤v)(hi:v<4104):authentic v (pl4092 v):=by
  apply packet_auth 4092 _ packetOK4092 bc4092 v lo
  change v<4104
  exact hi
theorem bc4104:boundaries 4104 packet4104=true:=by decide +kernel
abbrev pl4104 :=packetLookup 4104 packet4104
theorem pl4104OK (v:ℕ)(lo:4104≤v)(hi:v<4116):authentic v (pl4104 v):=by
  apply packet_auth 4104 _ packetOK4104 bc4104 v lo
  change v<4116
  exact hi
theorem bc4116:boundaries 4116 packet4116=true:=by decide +kernel
abbrev pl4116 :=packetLookup 4116 packet4116
theorem pl4116OK (v:ℕ)(lo:4116≤v)(hi:v<4128):authentic v (pl4116 v):=by
  apply packet_auth 4116 _ packetOK4116 bc4116 v lo
  change v<4128
  exact hi
theorem bc4128:boundaries 4128 packet4128=true:=by decide +kernel
abbrev pl4128 :=packetLookup 4128 packet4128
theorem pl4128OK (v:ℕ)(lo:4128≤v)(hi:v<4140):authentic v (pl4128 v):=by
  apply packet_auth 4128 _ packetOK4128 bc4128 v lo
  change v<4140
  exact hi
def findFYJ68 (v:ℕ):Column:=(if v<4104 then (if v<4092 then pl4080 v else pl4092 v) else (if v<4116 then pl4104 v else (if v<4128 then pl4116 v else pl4128 v)))
theorem findFYJ68OK (v:ℕ)(lo:4080≤v)(hi:v<4140):authentic v (findFYJ68 v):=by
 unfold findFYJ68
 split
 · split
   · exact pl4080OK v (by omega) (by omega)
   · exact pl4092OK v (by omega) (by omega)
 · split
   · exact pl4104OK v (by omega) (by omega)
   · split
     · exact pl4116OK v (by omega) (by omega)
     · exact pl4128OK v (by omega) (by omega)
#print axioms findFYJ68OK
end A344388.FineRun
