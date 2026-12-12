import FXOwner
import FYG27
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc1620:boundaries 1620 packet1620=true:=by decide +kernel
abbrev pl1620 :=packetLookup 1620 packet1620
theorem pl1620OK (v:ℕ)(lo:1620≤v)(hi:v<1632):authentic v (pl1620 v):=by
  apply packet_auth 1620 _ packetOK1620 bc1620 v lo
  change v<1632
  exact hi
theorem bc1632:boundaries 1632 packet1632=true:=by decide +kernel
abbrev pl1632 :=packetLookup 1632 packet1632
theorem pl1632OK (v:ℕ)(lo:1632≤v)(hi:v<1644):authentic v (pl1632 v):=by
  apply packet_auth 1632 _ packetOK1632 bc1632 v lo
  change v<1644
  exact hi
theorem bc1644:boundaries 1644 packet1644=true:=by decide +kernel
abbrev pl1644 :=packetLookup 1644 packet1644
theorem pl1644OK (v:ℕ)(lo:1644≤v)(hi:v<1656):authentic v (pl1644 v):=by
  apply packet_auth 1644 _ packetOK1644 bc1644 v lo
  change v<1656
  exact hi
theorem bc1656:boundaries 1656 packet1656=true:=by decide +kernel
abbrev pl1656 :=packetLookup 1656 packet1656
theorem pl1656OK (v:ℕ)(lo:1656≤v)(hi:v<1668):authentic v (pl1656 v):=by
  apply packet_auth 1656 _ packetOK1656 bc1656 v lo
  change v<1668
  exact hi
theorem bc1668:boundaries 1668 packet1668=true:=by decide +kernel
abbrev pl1668 :=packetLookup 1668 packet1668
theorem pl1668OK (v:ℕ)(lo:1668≤v)(hi:v<1680):authentic v (pl1668 v):=by
  apply packet_auth 1668 _ packetOK1668 bc1668 v lo
  change v<1680
  exact hi
def findFYJ27 (v:ℕ):Column:=(if v<1644 then (if v<1632 then pl1620 v else pl1632 v) else (if v<1656 then pl1644 v else (if v<1668 then pl1656 v else pl1668 v)))
theorem findFYJ27OK (v:ℕ)(lo:1620≤v)(hi:v<1680):authentic v (findFYJ27 v):=by
 unfold findFYJ27
 split
 · split
   · exact pl1620OK v (by omega) (by omega)
   · exact pl1632OK v (by omega) (by omega)
 · split
   · exact pl1644OK v (by omega) (by omega)
   · split
     · exact pl1656OK v (by omega) (by omega)
     · exact pl1668OK v (by omega) (by omega)
#print axioms findFYJ27OK
end A344388.FineRun
