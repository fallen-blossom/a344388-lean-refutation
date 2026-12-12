import FXOwner
import FYG67
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4020:boundaries 4020 packet4020=true:=by decide +kernel
abbrev pl4020 :=packetLookup 4020 packet4020
theorem pl4020OK (v:ℕ)(lo:4020≤v)(hi:v<4032):authentic v (pl4020 v):=by
  apply packet_auth 4020 _ packetOK4020 bc4020 v lo
  change v<4032
  exact hi
theorem bc4032:boundaries 4032 packet4032=true:=by decide +kernel
abbrev pl4032 :=packetLookup 4032 packet4032
theorem pl4032OK (v:ℕ)(lo:4032≤v)(hi:v<4044):authentic v (pl4032 v):=by
  apply packet_auth 4032 _ packetOK4032 bc4032 v lo
  change v<4044
  exact hi
theorem bc4044:boundaries 4044 packet4044=true:=by decide +kernel
abbrev pl4044 :=packetLookup 4044 packet4044
theorem pl4044OK (v:ℕ)(lo:4044≤v)(hi:v<4056):authentic v (pl4044 v):=by
  apply packet_auth 4044 _ packetOK4044 bc4044 v lo
  change v<4056
  exact hi
theorem bc4056:boundaries 4056 packet4056=true:=by decide +kernel
abbrev pl4056 :=packetLookup 4056 packet4056
theorem pl4056OK (v:ℕ)(lo:4056≤v)(hi:v<4068):authentic v (pl4056 v):=by
  apply packet_auth 4056 _ packetOK4056 bc4056 v lo
  change v<4068
  exact hi
theorem bc4068:boundaries 4068 packet4068=true:=by decide +kernel
abbrev pl4068 :=packetLookup 4068 packet4068
theorem pl4068OK (v:ℕ)(lo:4068≤v)(hi:v<4080):authentic v (pl4068 v):=by
  apply packet_auth 4068 _ packetOK4068 bc4068 v lo
  change v<4080
  exact hi
def findFYJ67 (v:ℕ):Column:=(if v<4044 then (if v<4032 then pl4020 v else pl4032 v) else (if v<4056 then pl4044 v else (if v<4068 then pl4056 v else pl4068 v)))
theorem findFYJ67OK (v:ℕ)(lo:4020≤v)(hi:v<4080):authentic v (findFYJ67 v):=by
 unfold findFYJ67
 split
 · split
   · exact pl4020OK v (by omega) (by omega)
   · exact pl4032OK v (by omega) (by omega)
 · split
   · exact pl4044OK v (by omega) (by omega)
   · split
     · exact pl4056OK v (by omega) (by omega)
     · exact pl4068OK v (by omega) (by omega)
#print axioms findFYJ67OK
end A344388.FineRun
