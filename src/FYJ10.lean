import FXOwner
import FYG10
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc600:boundaries 600 packet600=true:=by decide +kernel
abbrev pl600 :=packetLookup 600 packet600
theorem pl600OK (v:ℕ)(lo:600≤v)(hi:v<612):authentic v (pl600 v):=by
  apply packet_auth 600 _ packetOK600 bc600 v lo
  change v<612
  exact hi
theorem bc612:boundaries 612 packet612=true:=by decide +kernel
abbrev pl612 :=packetLookup 612 packet612
theorem pl612OK (v:ℕ)(lo:612≤v)(hi:v<624):authentic v (pl612 v):=by
  apply packet_auth 612 _ packetOK612 bc612 v lo
  change v<624
  exact hi
theorem bc624:boundaries 624 packet624=true:=by decide +kernel
abbrev pl624 :=packetLookup 624 packet624
theorem pl624OK (v:ℕ)(lo:624≤v)(hi:v<636):authentic v (pl624 v):=by
  apply packet_auth 624 _ packetOK624 bc624 v lo
  change v<636
  exact hi
theorem bc636:boundaries 636 packet636=true:=by decide +kernel
abbrev pl636 :=packetLookup 636 packet636
theorem pl636OK (v:ℕ)(lo:636≤v)(hi:v<648):authentic v (pl636 v):=by
  apply packet_auth 636 _ packetOK636 bc636 v lo
  change v<648
  exact hi
theorem bc648:boundaries 648 packet648=true:=by decide +kernel
abbrev pl648 :=packetLookup 648 packet648
theorem pl648OK (v:ℕ)(lo:648≤v)(hi:v<660):authentic v (pl648 v):=by
  apply packet_auth 648 _ packetOK648 bc648 v lo
  change v<660
  exact hi
def findFYJ10 (v:ℕ):Column:=(if v<624 then (if v<612 then pl600 v else pl612 v) else (if v<636 then pl624 v else (if v<648 then pl636 v else pl648 v)))
theorem findFYJ10OK (v:ℕ)(lo:600≤v)(hi:v<660):authentic v (findFYJ10 v):=by
 unfold findFYJ10
 split
 · split
   · exact pl600OK v (by omega) (by omega)
   · exact pl612OK v (by omega) (by omega)
 · split
   · exact pl624OK v (by omega) (by omega)
   · split
     · exact pl636OK v (by omega) (by omega)
     · exact pl648OK v (by omega) (by omega)
#print axioms findFYJ10OK
end A344388.FineRun
