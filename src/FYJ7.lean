import FXOwner
import FYG7
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc420:boundaries 420 packet420=true:=by decide +kernel
abbrev pl420 :=packetLookup 420 packet420
theorem pl420OK (v:ℕ)(lo:420≤v)(hi:v<432):authentic v (pl420 v):=by
  apply packet_auth 420 _ packetOK420 bc420 v lo
  change v<432
  exact hi
theorem bc432:boundaries 432 packet432=true:=by decide +kernel
abbrev pl432 :=packetLookup 432 packet432
theorem pl432OK (v:ℕ)(lo:432≤v)(hi:v<444):authentic v (pl432 v):=by
  apply packet_auth 432 _ packetOK432 bc432 v lo
  change v<444
  exact hi
theorem bc444:boundaries 444 packet444=true:=by decide +kernel
abbrev pl444 :=packetLookup 444 packet444
theorem pl444OK (v:ℕ)(lo:444≤v)(hi:v<456):authentic v (pl444 v):=by
  apply packet_auth 444 _ packetOK444 bc444 v lo
  change v<456
  exact hi
theorem bc456:boundaries 456 packet456=true:=by decide +kernel
abbrev pl456 :=packetLookup 456 packet456
theorem pl456OK (v:ℕ)(lo:456≤v)(hi:v<468):authentic v (pl456 v):=by
  apply packet_auth 456 _ packetOK456 bc456 v lo
  change v<468
  exact hi
theorem bc468:boundaries 468 packet468=true:=by decide +kernel
abbrev pl468 :=packetLookup 468 packet468
theorem pl468OK (v:ℕ)(lo:468≤v)(hi:v<480):authentic v (pl468 v):=by
  apply packet_auth 468 _ packetOK468 bc468 v lo
  change v<480
  exact hi
def findFYJ7 (v:ℕ):Column:=(if v<444 then (if v<432 then pl420 v else pl432 v) else (if v<456 then pl444 v else (if v<468 then pl456 v else pl468 v)))
theorem findFYJ7OK (v:ℕ)(lo:420≤v)(hi:v<480):authentic v (findFYJ7 v):=by
 unfold findFYJ7
 split
 · split
   · exact pl420OK v (by omega) (by omega)
   · exact pl432OK v (by omega) (by omega)
 · split
   · exact pl444OK v (by omega) (by omega)
   · split
     · exact pl456OK v (by omega) (by omega)
     · exact pl468OK v (by omega) (by omega)
#print axioms findFYJ7OK
end A344388.FineRun
