import FXOwner
import FYG9
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc540:boundaries 540 packet540=true:=by decide +kernel
abbrev pl540 :=packetLookup 540 packet540
theorem pl540OK (v:ℕ)(lo:540≤v)(hi:v<552):authentic v (pl540 v):=by
  apply packet_auth 540 _ packetOK540 bc540 v lo
  change v<552
  exact hi
theorem bc552:boundaries 552 packet552=true:=by decide +kernel
abbrev pl552 :=packetLookup 552 packet552
theorem pl552OK (v:ℕ)(lo:552≤v)(hi:v<564):authentic v (pl552 v):=by
  apply packet_auth 552 _ packetOK552 bc552 v lo
  change v<564
  exact hi
theorem bc564:boundaries 564 packet564=true:=by decide +kernel
abbrev pl564 :=packetLookup 564 packet564
theorem pl564OK (v:ℕ)(lo:564≤v)(hi:v<576):authentic v (pl564 v):=by
  apply packet_auth 564 _ packetOK564 bc564 v lo
  change v<576
  exact hi
theorem bc576:boundaries 576 packet576=true:=by decide +kernel
abbrev pl576 :=packetLookup 576 packet576
theorem pl576OK (v:ℕ)(lo:576≤v)(hi:v<588):authentic v (pl576 v):=by
  apply packet_auth 576 _ packetOK576 bc576 v lo
  change v<588
  exact hi
theorem bc588:boundaries 588 packet588=true:=by decide +kernel
abbrev pl588 :=packetLookup 588 packet588
theorem pl588OK (v:ℕ)(lo:588≤v)(hi:v<600):authentic v (pl588 v):=by
  apply packet_auth 588 _ packetOK588 bc588 v lo
  change v<600
  exact hi
def findFYJ9 (v:ℕ):Column:=(if v<564 then (if v<552 then pl540 v else pl552 v) else (if v<576 then pl564 v else (if v<588 then pl576 v else pl588 v)))
theorem findFYJ9OK (v:ℕ)(lo:540≤v)(hi:v<600):authentic v (findFYJ9 v):=by
 unfold findFYJ9
 split
 · split
   · exact pl540OK v (by omega) (by omega)
   · exact pl552OK v (by omega) (by omega)
 · split
   · exact pl564OK v (by omega) (by omega)
   · split
     · exact pl576OK v (by omega) (by omega)
     · exact pl588OK v (by omega) (by omega)
#print axioms findFYJ9OK
end A344388.FineRun
