import FXOwner
import FYG46
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc2760:boundaries 2760 packet2760=true:=by decide +kernel
abbrev pl2760 :=packetLookup 2760 packet2760
theorem pl2760OK (v:ℕ)(lo:2760≤v)(hi:v<2772):authentic v (pl2760 v):=by
  apply packet_auth 2760 _ packetOK2760 bc2760 v lo
  change v<2772
  exact hi
theorem bc2772:boundaries 2772 packet2772=true:=by decide +kernel
abbrev pl2772 :=packetLookup 2772 packet2772
theorem pl2772OK (v:ℕ)(lo:2772≤v)(hi:v<2784):authentic v (pl2772 v):=by
  apply packet_auth 2772 _ packetOK2772 bc2772 v lo
  change v<2784
  exact hi
theorem bc2784:boundaries 2784 packet2784=true:=by decide +kernel
abbrev pl2784 :=packetLookup 2784 packet2784
theorem pl2784OK (v:ℕ)(lo:2784≤v)(hi:v<2796):authentic v (pl2784 v):=by
  apply packet_auth 2784 _ packetOK2784 bc2784 v lo
  change v<2796
  exact hi
theorem bc2796:boundaries 2796 packet2796=true:=by decide +kernel
abbrev pl2796 :=packetLookup 2796 packet2796
theorem pl2796OK (v:ℕ)(lo:2796≤v)(hi:v<2808):authentic v (pl2796 v):=by
  apply packet_auth 2796 _ packetOK2796 bc2796 v lo
  change v<2808
  exact hi
theorem bc2808:boundaries 2808 packet2808=true:=by decide +kernel
abbrev pl2808 :=packetLookup 2808 packet2808
theorem pl2808OK (v:ℕ)(lo:2808≤v)(hi:v<2820):authentic v (pl2808 v):=by
  apply packet_auth 2808 _ packetOK2808 bc2808 v lo
  change v<2820
  exact hi
def findFYJ46 (v:ℕ):Column:=(if v<2784 then (if v<2772 then pl2760 v else pl2772 v) else (if v<2796 then pl2784 v else (if v<2808 then pl2796 v else pl2808 v)))
theorem findFYJ46OK (v:ℕ)(lo:2760≤v)(hi:v<2820):authentic v (findFYJ46 v):=by
 unfold findFYJ46
 split
 · split
   · exact pl2760OK v (by omega) (by omega)
   · exact pl2772OK v (by omega) (by omega)
 · split
   · exact pl2784OK v (by omega) (by omega)
   · split
     · exact pl2796OK v (by omega) (by omega)
     · exact pl2808OK v (by omega) (by omega)
#print axioms findFYJ46OK
end A344388.FineRun
