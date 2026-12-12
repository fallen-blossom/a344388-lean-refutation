import FXOwner
import FYG12
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc720:boundaries 720 packet720=true:=by decide +kernel
abbrev pl720 :=packetLookup 720 packet720
theorem pl720OK (v:ℕ)(lo:720≤v)(hi:v<732):authentic v (pl720 v):=by
  apply packet_auth 720 _ packetOK720 bc720 v lo
  change v<732
  exact hi
theorem bc732:boundaries 732 packet732=true:=by decide +kernel
abbrev pl732 :=packetLookup 732 packet732
theorem pl732OK (v:ℕ)(lo:732≤v)(hi:v<744):authentic v (pl732 v):=by
  apply packet_auth 732 _ packetOK732 bc732 v lo
  change v<744
  exact hi
theorem bc744:boundaries 744 packet744=true:=by decide +kernel
abbrev pl744 :=packetLookup 744 packet744
theorem pl744OK (v:ℕ)(lo:744≤v)(hi:v<756):authentic v (pl744 v):=by
  apply packet_auth 744 _ packetOK744 bc744 v lo
  change v<756
  exact hi
theorem bc756:boundaries 756 packet756=true:=by decide +kernel
abbrev pl756 :=packetLookup 756 packet756
theorem pl756OK (v:ℕ)(lo:756≤v)(hi:v<768):authentic v (pl756 v):=by
  apply packet_auth 756 _ packetOK756 bc756 v lo
  change v<768
  exact hi
theorem bc768:boundaries 768 packet768=true:=by decide +kernel
abbrev pl768 :=packetLookup 768 packet768
theorem pl768OK (v:ℕ)(lo:768≤v)(hi:v<780):authentic v (pl768 v):=by
  apply packet_auth 768 _ packetOK768 bc768 v lo
  change v<780
  exact hi
def findFYJ12 (v:ℕ):Column:=(if v<744 then (if v<732 then pl720 v else pl732 v) else (if v<756 then pl744 v else (if v<768 then pl756 v else pl768 v)))
theorem findFYJ12OK (v:ℕ)(lo:720≤v)(hi:v<780):authentic v (findFYJ12 v):=by
 unfold findFYJ12
 split
 · split
   · exact pl720OK v (by omega) (by omega)
   · exact pl732OK v (by omega) (by omega)
 · split
   · exact pl744OK v (by omega) (by omega)
   · split
     · exact pl756OK v (by omega) (by omega)
     · exact pl768OK v (by omega) (by omega)
#print axioms findFYJ12OK
end A344388.FineRun
