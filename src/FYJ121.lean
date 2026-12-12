import FXOwner
import FYG121
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc5028:boundaries 5028 packet5028=true:=by decide +kernel
abbrev pl5028 :=packetLookup 5028 packet5028
theorem pl5028OK (v:ℕ)(lo:5028≤v)(hi:v<5030):authentic v (pl5028 v):=by
  apply packet_auth 5028 _ packetOK5028 bc5028 v lo
  change v<5030
  exact hi
theorem bc5030:boundaries 5030 packet5030=true:=by decide +kernel
abbrev pl5030 :=packetLookup 5030 packet5030
theorem pl5030OK (v:ℕ)(lo:5030≤v)(hi:v<5032):authentic v (pl5030 v):=by
  apply packet_auth 5030 _ packetOK5030 bc5030 v lo
  change v<5032
  exact hi
def findFYJ121 (v:ℕ):Column:=(if v<5030 then pl5028 v else pl5030 v)
theorem findFYJ121OK (v:ℕ)(lo:5028≤v)(hi:v<5032):authentic v (findFYJ121 v):=by
 unfold findFYJ121
 split
 · exact pl5028OK v (by omega) (by omega)
 · exact pl5030OK v (by omega) (by omega)
#print axioms findFYJ121OK
end A344388.FineRun
