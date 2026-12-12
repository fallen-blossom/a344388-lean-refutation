import FXOwner
import FYG84
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4795:boundaries 4795 packet4795=true:=by decide +kernel
abbrev pl4795 :=packetLookup 4795 packet4795
theorem pl4795OK (v:ℕ)(lo:4795≤v)(hi:v<4800):authentic v (pl4795 v):=by
  apply packet_auth 4795 _ packetOK4795 bc4795 v lo
  change v<4800
  exact hi
theorem bc4800:boundaries 4800 packet4800=true:=by decide +kernel
abbrev pl4800 :=packetLookup 4800 packet4800
theorem pl4800OK (v:ℕ)(lo:4800≤v)(hi:v<4805):authentic v (pl4800 v):=by
  apply packet_auth 4800 _ packetOK4800 bc4800 v lo
  change v<4805
  exact hi
theorem bc4805:boundaries 4805 packet4805=true:=by decide +kernel
abbrev pl4805 :=packetLookup 4805 packet4805
theorem pl4805OK (v:ℕ)(lo:4805≤v)(hi:v<4810):authentic v (pl4805 v):=by
  apply packet_auth 4805 _ packetOK4805 bc4805 v lo
  change v<4810
  exact hi
def findFYJ84 (v:ℕ):Column:=(if v<4800 then pl4795 v else (if v<4805 then pl4800 v else pl4805 v))
theorem findFYJ84OK (v:ℕ)(lo:4795≤v)(hi:v<4810):authentic v (findFYJ84 v):=by
 unfold findFYJ84
 split
 · exact pl4795OK v (by omega) (by omega)
 · split
   · exact pl4800OK v (by omega) (by omega)
   · exact pl4805OK v (by omega) (by omega)
#print axioms findFYJ84OK
end A344388.FineRun
