import FXOwner
import FYG77
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4608:boundaries 4608 packet4608=true:=by decide +kernel
abbrev pl4608 :=packetLookup 4608 packet4608
theorem pl4608OK (v:ℕ)(lo:4608≤v)(hi:v<4620):authentic v (pl4608 v):=by
  apply packet_auth 4608 _ packetOK4608 bc4608 v lo
  change v<4620
  exact hi
theorem bc4620:boundaries 4620 packet4620=true:=by decide +kernel
abbrev pl4620 :=packetLookup 4620 packet4620
theorem pl4620OK (v:ℕ)(lo:4620≤v)(hi:v<4632):authentic v (pl4620 v):=by
  apply packet_auth 4620 _ packetOK4620 bc4620 v lo
  change v<4632
  exact hi
theorem bc4632:boundaries 4632 packet4632=true:=by decide +kernel
abbrev pl4632 :=packetLookup 4632 packet4632
theorem pl4632OK (v:ℕ)(lo:4632≤v)(hi:v<4644):authentic v (pl4632 v):=by
  apply packet_auth 4632 _ packetOK4632 bc4632 v lo
  change v<4644
  exact hi
theorem bc4644:boundaries 4644 packet4644=true:=by decide +kernel
abbrev pl4644 :=packetLookup 4644 packet4644
theorem pl4644OK (v:ℕ)(lo:4644≤v)(hi:v<4655):authentic v (pl4644 v):=by
  apply packet_auth 4644 _ packetOK4644 bc4644 v lo
  change v<4655
  exact hi
def findFYJ77 (v:ℕ):Column:=(if v<4632 then (if v<4620 then pl4608 v else pl4620 v) else (if v<4644 then pl4632 v else pl4644 v))
theorem findFYJ77OK (v:ℕ)(lo:4608≤v)(hi:v<4655):authentic v (findFYJ77 v):=by
 unfold findFYJ77
 split
 · split
   · exact pl4608OK v (by omega) (by omega)
   · exact pl4620OK v (by omega) (by omega)
 · split
   · exact pl4632OK v (by omega) (by omega)
   · exact pl4644OK v (by omega) (by omega)
#print axioms findFYJ77OK
end A344388.FineRun
