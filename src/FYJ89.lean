import FXOwner
import FYG89
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc4861:boundaries 4861 packet4861=true:=by decide +kernel
abbrev pl4861 :=packetLookup 4861 packet4861
theorem pl4861OK (v:ℕ)(lo:4861≤v)(hi:v<4864):authentic v (pl4861 v):=by
  apply packet_auth 4861 _ packetOK4861 bc4861 v lo
  change v<4864
  exact hi
theorem bc4864:boundaries 4864 packet4864=true:=by decide +kernel
abbrev pl4864 :=packetLookup 4864 packet4864
theorem pl4864OK (v:ℕ)(lo:4864≤v)(hi:v<4867):authentic v (pl4864 v):=by
  apply packet_auth 4864 _ packetOK4864 bc4864 v lo
  change v<4867
  exact hi
theorem bc4867:boundaries 4867 packet4867=true:=by decide +kernel
abbrev pl4867 :=packetLookup 4867 packet4867
theorem pl4867OK (v:ℕ)(lo:4867≤v)(hi:v<4870):authentic v (pl4867 v):=by
  apply packet_auth 4867 _ packetOK4867 bc4867 v lo
  change v<4870
  exact hi
def findFYJ89 (v:ℕ):Column:=(if v<4864 then pl4861 v else (if v<4867 then pl4864 v else pl4867 v))
theorem findFYJ89OK (v:ℕ)(lo:4861≤v)(hi:v<4870):authentic v (findFYJ89 v):=by
 unfold findFYJ89
 split
 · exact pl4861OK v (by omega) (by omega)
 · split
   · exact pl4864OK v (by omega) (by omega)
   · exact pl4867OK v (by omega) (by omega)
#print axioms findFYJ89OK
end A344388.FineRun
