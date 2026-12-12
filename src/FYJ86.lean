import FXOwner
import FYG86
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4825:boundaries 4825 packet4825=true:=by decide +kernel
abbrev pl4825 :=packetLookup 4825 packet4825
theorem pl4825OK (v:ℕ)(lo:4825≤v)(hi:v<4829):authentic v (pl4825 v):=by
  apply packet_auth 4825 _ packetOK4825 bc4825 v lo
  change v<4829
  exact hi
theorem bc4829:boundaries 4829 packet4829=true:=by decide +kernel
abbrev pl4829 :=packetLookup 4829 packet4829
theorem pl4829OK (v:ℕ)(lo:4829≤v)(hi:v<4833):authentic v (pl4829 v):=by
  apply packet_auth 4829 _ packetOK4829 bc4829 v lo
  change v<4833
  exact hi
theorem bc4833:boundaries 4833 packet4833=true:=by decide +kernel
abbrev pl4833 :=packetLookup 4833 packet4833
theorem pl4833OK (v:ℕ)(lo:4833≤v)(hi:v<4837):authentic v (pl4833 v):=by
  apply packet_auth 4833 _ packetOK4833 bc4833 v lo
  change v<4837
  exact hi
def findFYJ86 (v:ℕ):Column:=(if v<4829 then pl4825 v else (if v<4833 then pl4829 v else pl4833 v))
theorem findFYJ86OK (v:ℕ)(lo:4825≤v)(hi:v<4837):authentic v (findFYJ86 v):=by
 unfold findFYJ86
 split
 · exact pl4825OK v (by omega) (by omega)
 · split
   · exact pl4829OK v (by omega) (by omega)
   · exact pl4833OK v (by omega) (by omega)
#print axioms findFYJ86OK
end A344388.FineRun
