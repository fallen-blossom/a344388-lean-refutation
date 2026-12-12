import FXOwner
import FYG13
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc780:boundaries 780 packet780=true:=by decide +kernel
abbrev pl780 :=packetLookup 780 packet780
theorem pl780OK (v:ℕ)(lo:780≤v)(hi:v<792):authentic v (pl780 v):=by
  apply packet_auth 780 _ packetOK780 bc780 v lo
  change v<792
  exact hi
theorem bc792:boundaries 792 packet792=true:=by decide +kernel
abbrev pl792 :=packetLookup 792 packet792
theorem pl792OK (v:ℕ)(lo:792≤v)(hi:v<804):authentic v (pl792 v):=by
  apply packet_auth 792 _ packetOK792 bc792 v lo
  change v<804
  exact hi
theorem bc804:boundaries 804 packet804=true:=by decide +kernel
abbrev pl804 :=packetLookup 804 packet804
theorem pl804OK (v:ℕ)(lo:804≤v)(hi:v<816):authentic v (pl804 v):=by
  apply packet_auth 804 _ packetOK804 bc804 v lo
  change v<816
  exact hi
theorem bc816:boundaries 816 packet816=true:=by decide +kernel
abbrev pl816 :=packetLookup 816 packet816
theorem pl816OK (v:ℕ)(lo:816≤v)(hi:v<828):authentic v (pl816 v):=by
  apply packet_auth 816 _ packetOK816 bc816 v lo
  change v<828
  exact hi
theorem bc828:boundaries 828 packet828=true:=by decide +kernel
abbrev pl828 :=packetLookup 828 packet828
theorem pl828OK (v:ℕ)(lo:828≤v)(hi:v<840):authentic v (pl828 v):=by
  apply packet_auth 828 _ packetOK828 bc828 v lo
  change v<840
  exact hi
def findFYJ13 (v:ℕ):Column:=(if v<804 then (if v<792 then pl780 v else pl792 v) else (if v<816 then pl804 v else (if v<828 then pl816 v else pl828 v)))
theorem findFYJ13OK (v:ℕ)(lo:780≤v)(hi:v<840):authentic v (findFYJ13 v):=by
 unfold findFYJ13
 split
 · split
   · exact pl780OK v (by omega) (by omega)
   · exact pl792OK v (by omega) (by omega)
 · split
   · exact pl804OK v (by omega) (by omega)
   · split
     · exact pl816OK v (by omega) (by omega)
     · exact pl828OK v (by omega) (by omega)
#print axioms findFYJ13OK
end A344388.FineRun
