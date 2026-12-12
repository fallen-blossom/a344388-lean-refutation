import FXOwner
import FYG61
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc3660:boundaries 3660 packet3660=true:=by decide +kernel
abbrev pl3660 :=packetLookup 3660 packet3660
theorem pl3660OK (v:ℕ)(lo:3660≤v)(hi:v<3672):authentic v (pl3660 v):=by
  apply packet_auth 3660 _ packetOK3660 bc3660 v lo
  change v<3672
  exact hi
theorem bc3672:boundaries 3672 packet3672=true:=by decide +kernel
abbrev pl3672 :=packetLookup 3672 packet3672
theorem pl3672OK (v:ℕ)(lo:3672≤v)(hi:v<3684):authentic v (pl3672 v):=by
  apply packet_auth 3672 _ packetOK3672 bc3672 v lo
  change v<3684
  exact hi
theorem bc3684:boundaries 3684 packet3684=true:=by decide +kernel
abbrev pl3684 :=packetLookup 3684 packet3684
theorem pl3684OK (v:ℕ)(lo:3684≤v)(hi:v<3696):authentic v (pl3684 v):=by
  apply packet_auth 3684 _ packetOK3684 bc3684 v lo
  change v<3696
  exact hi
theorem bc3696:boundaries 3696 packet3696=true:=by decide +kernel
abbrev pl3696 :=packetLookup 3696 packet3696
theorem pl3696OK (v:ℕ)(lo:3696≤v)(hi:v<3708):authentic v (pl3696 v):=by
  apply packet_auth 3696 _ packetOK3696 bc3696 v lo
  change v<3708
  exact hi
theorem bc3708:boundaries 3708 packet3708=true:=by decide +kernel
abbrev pl3708 :=packetLookup 3708 packet3708
theorem pl3708OK (v:ℕ)(lo:3708≤v)(hi:v<3720):authentic v (pl3708 v):=by
  apply packet_auth 3708 _ packetOK3708 bc3708 v lo
  change v<3720
  exact hi
def findFYJ61 (v:ℕ):Column:=(if v<3684 then (if v<3672 then pl3660 v else pl3672 v) else (if v<3696 then pl3684 v else (if v<3708 then pl3696 v else pl3708 v)))
theorem findFYJ61OK (v:ℕ)(lo:3660≤v)(hi:v<3720):authentic v (findFYJ61 v):=by
 unfold findFYJ61
 split
 · split
   · exact pl3660OK v (by omega) (by omega)
   · exact pl3672OK v (by omega) (by omega)
 · split
   · exact pl3684OK v (by omega) (by omega)
   · split
     · exact pl3696OK v (by omega) (by omega)
     · exact pl3708OK v (by omega) (by omega)
#print axioms findFYJ61OK
end A344388.FineRun
