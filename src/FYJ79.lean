import FXOwner
import FYG79
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4686:boundaries 4686 packet4686=true:=by decide +kernel
abbrev pl4686 :=packetLookup 4686 packet4686
theorem pl4686OK (v:ℕ)(lo:4686≤v)(hi:v<4695):authentic v (pl4686 v):=by
  apply packet_auth 4686 _ packetOK4686 bc4686 v lo
  change v<4695
  exact hi
theorem bc4695:boundaries 4695 packet4695=true:=by decide +kernel
abbrev pl4695 :=packetLookup 4695 packet4695
theorem pl4695OK (v:ℕ)(lo:4695≤v)(hi:v<4704):authentic v (pl4695 v):=by
  apply packet_auth 4695 _ packetOK4695 bc4695 v lo
  change v<4704
  exact hi
theorem bc4704:boundaries 4704 packet4704=true:=by decide +kernel
abbrev pl4704 :=packetLookup 4704 packet4704
theorem pl4704OK (v:ℕ)(lo:4704≤v)(hi:v<4713):authentic v (pl4704 v):=by
  apply packet_auth 4704 _ packetOK4704 bc4704 v lo
  change v<4713
  exact hi
def findFYJ79 (v:ℕ):Column:=(if v<4695 then pl4686 v else (if v<4704 then pl4695 v else pl4704 v))
theorem findFYJ79OK (v:ℕ)(lo:4686≤v)(hi:v<4713):authentic v (findFYJ79 v):=by
 unfold findFYJ79
 split
 · exact pl4686OK v (by omega) (by omega)
 · split
   · exact pl4695OK v (by omega) (by omega)
   · exact pl4704OK v (by omega) (by omega)
#print axioms findFYJ79OK
end A344388.FineRun
