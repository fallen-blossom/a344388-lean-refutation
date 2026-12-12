import FXOwner
import FYG45
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc2700:boundaries 2700 packet2700=true:=by decide +kernel
abbrev pl2700 :=packetLookup 2700 packet2700
theorem pl2700OK (v:ℕ)(lo:2700≤v)(hi:v<2712):authentic v (pl2700 v):=by
  apply packet_auth 2700 _ packetOK2700 bc2700 v lo
  change v<2712
  exact hi
theorem bc2712:boundaries 2712 packet2712=true:=by decide +kernel
abbrev pl2712 :=packetLookup 2712 packet2712
theorem pl2712OK (v:ℕ)(lo:2712≤v)(hi:v<2724):authentic v (pl2712 v):=by
  apply packet_auth 2712 _ packetOK2712 bc2712 v lo
  change v<2724
  exact hi
theorem bc2724:boundaries 2724 packet2724=true:=by decide +kernel
abbrev pl2724 :=packetLookup 2724 packet2724
theorem pl2724OK (v:ℕ)(lo:2724≤v)(hi:v<2736):authentic v (pl2724 v):=by
  apply packet_auth 2724 _ packetOK2724 bc2724 v lo
  change v<2736
  exact hi
theorem bc2736:boundaries 2736 packet2736=true:=by decide +kernel
abbrev pl2736 :=packetLookup 2736 packet2736
theorem pl2736OK (v:ℕ)(lo:2736≤v)(hi:v<2748):authentic v (pl2736 v):=by
  apply packet_auth 2736 _ packetOK2736 bc2736 v lo
  change v<2748
  exact hi
theorem bc2748:boundaries 2748 packet2748=true:=by decide +kernel
abbrev pl2748 :=packetLookup 2748 packet2748
theorem pl2748OK (v:ℕ)(lo:2748≤v)(hi:v<2760):authentic v (pl2748 v):=by
  apply packet_auth 2748 _ packetOK2748 bc2748 v lo
  change v<2760
  exact hi
def findFYJ45 (v:ℕ):Column:=(if v<2724 then (if v<2712 then pl2700 v else pl2712 v) else (if v<2736 then pl2724 v else (if v<2748 then pl2736 v else pl2748 v)))
theorem findFYJ45OK (v:ℕ)(lo:2700≤v)(hi:v<2760):authentic v (findFYJ45 v):=by
 unfold findFYJ45
 split
 · split
   · exact pl2700OK v (by omega) (by omega)
   · exact pl2712OK v (by omega) (by omega)
 · split
   · exact pl2724OK v (by omega) (by omega)
   · split
     · exact pl2736OK v (by omega) (by omega)
     · exact pl2748OK v (by omega) (by omega)
#print axioms findFYJ45OK
end A344388.FineRun
