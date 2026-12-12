import FXOwner
import FYG0
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc0:boundaries 0 packet0=true:=by decide +kernel
abbrev pl0 :=packetLookup 0 packet0
theorem pl0OK (v:ℕ)(lo:0≤v)(hi:v<12):authentic v (pl0 v):=by
  apply packet_auth 0 _ packetOK0 bc0 v lo
  change v<12
  exact hi
theorem bc12:boundaries 12 packet12=true:=by decide +kernel
abbrev pl12 :=packetLookup 12 packet12
theorem pl12OK (v:ℕ)(lo:12≤v)(hi:v<24):authentic v (pl12 v):=by
  apply packet_auth 12 _ packetOK12 bc12 v lo
  change v<24
  exact hi
theorem bc24:boundaries 24 packet24=true:=by decide +kernel
abbrev pl24 :=packetLookup 24 packet24
theorem pl24OK (v:ℕ)(lo:24≤v)(hi:v<36):authentic v (pl24 v):=by
  apply packet_auth 24 _ packetOK24 bc24 v lo
  change v<36
  exact hi
theorem bc36:boundaries 36 packet36=true:=by decide +kernel
abbrev pl36 :=packetLookup 36 packet36
theorem pl36OK (v:ℕ)(lo:36≤v)(hi:v<48):authentic v (pl36 v):=by
  apply packet_auth 36 _ packetOK36 bc36 v lo
  change v<48
  exact hi
theorem bc48:boundaries 48 packet48=true:=by decide +kernel
abbrev pl48 :=packetLookup 48 packet48
theorem pl48OK (v:ℕ)(lo:48≤v)(hi:v<60):authentic v (pl48 v):=by
  apply packet_auth 48 _ packetOK48 bc48 v lo
  change v<60
  exact hi
def findFYJ0 (v:ℕ):Column:=(if v<24 then (if v<12 then pl0 v else pl12 v) else (if v<36 then pl24 v else (if v<48 then pl36 v else pl48 v)))
theorem findFYJ0OK (v:ℕ)(lo:0≤v)(hi:v<60):authentic v (findFYJ0 v):=by
 unfold findFYJ0
 split
 · split
   · exact pl0OK v (by omega) (by omega)
   · exact pl12OK v (by omega) (by omega)
 · split
   · exact pl24OK v (by omega) (by omega)
   · split
     · exact pl36OK v (by omega) (by omega)
     · exact pl48OK v (by omega) (by omega)
#print axioms findFYJ0OK
end A344388.FineRun
