import FXOwner
import FYG49
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc2940:boundaries 2940 packet2940=true:=by decide +kernel
abbrev pl2940 :=packetLookup 2940 packet2940
theorem pl2940OK (v:ℕ)(lo:2940≤v)(hi:v<2952):authentic v (pl2940 v):=by
  apply packet_auth 2940 _ packetOK2940 bc2940 v lo
  change v<2952
  exact hi
theorem bc2952:boundaries 2952 packet2952=true:=by decide +kernel
abbrev pl2952 :=packetLookup 2952 packet2952
theorem pl2952OK (v:ℕ)(lo:2952≤v)(hi:v<2964):authentic v (pl2952 v):=by
  apply packet_auth 2952 _ packetOK2952 bc2952 v lo
  change v<2964
  exact hi
theorem bc2964:boundaries 2964 packet2964=true:=by decide +kernel
abbrev pl2964 :=packetLookup 2964 packet2964
theorem pl2964OK (v:ℕ)(lo:2964≤v)(hi:v<2976):authentic v (pl2964 v):=by
  apply packet_auth 2964 _ packetOK2964 bc2964 v lo
  change v<2976
  exact hi
theorem bc2976:boundaries 2976 packet2976=true:=by decide +kernel
abbrev pl2976 :=packetLookup 2976 packet2976
theorem pl2976OK (v:ℕ)(lo:2976≤v)(hi:v<2988):authentic v (pl2976 v):=by
  apply packet_auth 2976 _ packetOK2976 bc2976 v lo
  change v<2988
  exact hi
theorem bc2988:boundaries 2988 packet2988=true:=by decide +kernel
abbrev pl2988 :=packetLookup 2988 packet2988
theorem pl2988OK (v:ℕ)(lo:2988≤v)(hi:v<3000):authentic v (pl2988 v):=by
  apply packet_auth 2988 _ packetOK2988 bc2988 v lo
  change v<3000
  exact hi
def findFYJ49 (v:ℕ):Column:=(if v<2964 then (if v<2952 then pl2940 v else pl2952 v) else (if v<2976 then pl2964 v else (if v<2988 then pl2976 v else pl2988 v)))
theorem findFYJ49OK (v:ℕ)(lo:2940≤v)(hi:v<3000):authentic v (findFYJ49 v):=by
 unfold findFYJ49
 split
 · split
   · exact pl2940OK v (by omega) (by omega)
   · exact pl2952OK v (by omega) (by omega)
 · split
   · exact pl2964OK v (by omega) (by omega)
   · split
     · exact pl2976OK v (by omega) (by omega)
     · exact pl2988OK v (by omega) (by omega)
#print axioms findFYJ49OK
end A344388.FineRun
