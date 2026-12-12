import FXOwner
import FYG17
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc1020:boundaries 1020 packet1020=true:=by decide +kernel
abbrev pl1020 :=packetLookup 1020 packet1020
theorem pl1020OK (v:ℕ)(lo:1020≤v)(hi:v<1032):authentic v (pl1020 v):=by
  apply packet_auth 1020 _ packetOK1020 bc1020 v lo
  change v<1032
  exact hi
theorem bc1032:boundaries 1032 packet1032=true:=by decide +kernel
abbrev pl1032 :=packetLookup 1032 packet1032
theorem pl1032OK (v:ℕ)(lo:1032≤v)(hi:v<1044):authentic v (pl1032 v):=by
  apply packet_auth 1032 _ packetOK1032 bc1032 v lo
  change v<1044
  exact hi
theorem bc1044:boundaries 1044 packet1044=true:=by decide +kernel
abbrev pl1044 :=packetLookup 1044 packet1044
theorem pl1044OK (v:ℕ)(lo:1044≤v)(hi:v<1056):authentic v (pl1044 v):=by
  apply packet_auth 1044 _ packetOK1044 bc1044 v lo
  change v<1056
  exact hi
theorem bc1056:boundaries 1056 packet1056=true:=by decide +kernel
abbrev pl1056 :=packetLookup 1056 packet1056
theorem pl1056OK (v:ℕ)(lo:1056≤v)(hi:v<1068):authentic v (pl1056 v):=by
  apply packet_auth 1056 _ packetOK1056 bc1056 v lo
  change v<1068
  exact hi
theorem bc1068:boundaries 1068 packet1068=true:=by decide +kernel
abbrev pl1068 :=packetLookup 1068 packet1068
theorem pl1068OK (v:ℕ)(lo:1068≤v)(hi:v<1080):authentic v (pl1068 v):=by
  apply packet_auth 1068 _ packetOK1068 bc1068 v lo
  change v<1080
  exact hi
def findFYJ17 (v:ℕ):Column:=(if v<1044 then (if v<1032 then pl1020 v else pl1032 v) else (if v<1056 then pl1044 v else (if v<1068 then pl1056 v else pl1068 v)))
theorem findFYJ17OK (v:ℕ)(lo:1020≤v)(hi:v<1080):authentic v (findFYJ17 v):=by
 unfold findFYJ17
 split
 · split
   · exact pl1020OK v (by omega) (by omega)
   · exact pl1032OK v (by omega) (by omega)
 · split
   · exact pl1044OK v (by omega) (by omega)
   · split
     · exact pl1056OK v (by omega) (by omega)
     · exact pl1068OK v (by omega) (by omega)
#print axioms findFYJ17OK
end A344388.FineRun
