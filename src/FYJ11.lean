import FXOwner
import FYG11
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc660:boundaries 660 packet660=true:=by decide +kernel
abbrev pl660 :=packetLookup 660 packet660
theorem pl660OK (v:ℕ)(lo:660≤v)(hi:v<672):authentic v (pl660 v):=by
  apply packet_auth 660 _ packetOK660 bc660 v lo
  change v<672
  exact hi
theorem bc672:boundaries 672 packet672=true:=by decide +kernel
abbrev pl672 :=packetLookup 672 packet672
theorem pl672OK (v:ℕ)(lo:672≤v)(hi:v<684):authentic v (pl672 v):=by
  apply packet_auth 672 _ packetOK672 bc672 v lo
  change v<684
  exact hi
theorem bc684:boundaries 684 packet684=true:=by decide +kernel
abbrev pl684 :=packetLookup 684 packet684
theorem pl684OK (v:ℕ)(lo:684≤v)(hi:v<696):authentic v (pl684 v):=by
  apply packet_auth 684 _ packetOK684 bc684 v lo
  change v<696
  exact hi
theorem bc696:boundaries 696 packet696=true:=by decide +kernel
abbrev pl696 :=packetLookup 696 packet696
theorem pl696OK (v:ℕ)(lo:696≤v)(hi:v<708):authentic v (pl696 v):=by
  apply packet_auth 696 _ packetOK696 bc696 v lo
  change v<708
  exact hi
theorem bc708:boundaries 708 packet708=true:=by decide +kernel
abbrev pl708 :=packetLookup 708 packet708
theorem pl708OK (v:ℕ)(lo:708≤v)(hi:v<720):authentic v (pl708 v):=by
  apply packet_auth 708 _ packetOK708 bc708 v lo
  change v<720
  exact hi
def findFYJ11 (v:ℕ):Column:=(if v<684 then (if v<672 then pl660 v else pl672 v) else (if v<696 then pl684 v else (if v<708 then pl696 v else pl708 v)))
theorem findFYJ11OK (v:ℕ)(lo:660≤v)(hi:v<720):authentic v (findFYJ11 v):=by
 unfold findFYJ11
 split
 · split
   · exact pl660OK v (by omega) (by omega)
   · exact pl672OK v (by omega) (by omega)
 · split
   · exact pl684OK v (by omega) (by omega)
   · split
     · exact pl696OK v (by omega) (by omega)
     · exact pl708OK v (by omega) (by omega)
#print axioms findFYJ11OK
end A344388.FineRun
