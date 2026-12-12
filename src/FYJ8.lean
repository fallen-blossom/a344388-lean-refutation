import FXOwner
import FYG8
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc480:boundaries 480 packet480=true:=by decide +kernel
abbrev pl480 :=packetLookup 480 packet480
theorem pl480OK (v:ℕ)(lo:480≤v)(hi:v<492):authentic v (pl480 v):=by
  apply packet_auth 480 _ packetOK480 bc480 v lo
  change v<492
  exact hi
theorem bc492:boundaries 492 packet492=true:=by decide +kernel
abbrev pl492 :=packetLookup 492 packet492
theorem pl492OK (v:ℕ)(lo:492≤v)(hi:v<504):authentic v (pl492 v):=by
  apply packet_auth 492 _ packetOK492 bc492 v lo
  change v<504
  exact hi
theorem bc504:boundaries 504 packet504=true:=by decide +kernel
abbrev pl504 :=packetLookup 504 packet504
theorem pl504OK (v:ℕ)(lo:504≤v)(hi:v<516):authentic v (pl504 v):=by
  apply packet_auth 504 _ packetOK504 bc504 v lo
  change v<516
  exact hi
theorem bc516:boundaries 516 packet516=true:=by decide +kernel
abbrev pl516 :=packetLookup 516 packet516
theorem pl516OK (v:ℕ)(lo:516≤v)(hi:v<528):authentic v (pl516 v):=by
  apply packet_auth 516 _ packetOK516 bc516 v lo
  change v<528
  exact hi
theorem bc528:boundaries 528 packet528=true:=by decide +kernel
abbrev pl528 :=packetLookup 528 packet528
theorem pl528OK (v:ℕ)(lo:528≤v)(hi:v<540):authentic v (pl528 v):=by
  apply packet_auth 528 _ packetOK528 bc528 v lo
  change v<540
  exact hi
def findFYJ8 (v:ℕ):Column:=(if v<504 then (if v<492 then pl480 v else pl492 v) else (if v<516 then pl504 v else (if v<528 then pl516 v else pl528 v)))
theorem findFYJ8OK (v:ℕ)(lo:480≤v)(hi:v<540):authentic v (findFYJ8 v):=by
 unfold findFYJ8
 split
 · split
   · exact pl480OK v (by omega) (by omega)
   · exact pl492OK v (by omega) (by omega)
 · split
   · exact pl504OK v (by omega) (by omega)
   · split
     · exact pl516OK v (by omega) (by omega)
     · exact pl528OK v (by omega) (by omega)
#print axioms findFYJ8OK
end A344388.FineRun
