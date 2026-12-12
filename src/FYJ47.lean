import FXOwner
import FYG47
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc2820:boundaries 2820 packet2820=true:=by decide +kernel
abbrev pl2820 :=packetLookup 2820 packet2820
theorem pl2820OK (v:ℕ)(lo:2820≤v)(hi:v<2832):authentic v (pl2820 v):=by
  apply packet_auth 2820 _ packetOK2820 bc2820 v lo
  change v<2832
  exact hi
theorem bc2832:boundaries 2832 packet2832=true:=by decide +kernel
abbrev pl2832 :=packetLookup 2832 packet2832
theorem pl2832OK (v:ℕ)(lo:2832≤v)(hi:v<2844):authentic v (pl2832 v):=by
  apply packet_auth 2832 _ packetOK2832 bc2832 v lo
  change v<2844
  exact hi
theorem bc2844:boundaries 2844 packet2844=true:=by decide +kernel
abbrev pl2844 :=packetLookup 2844 packet2844
theorem pl2844OK (v:ℕ)(lo:2844≤v)(hi:v<2856):authentic v (pl2844 v):=by
  apply packet_auth 2844 _ packetOK2844 bc2844 v lo
  change v<2856
  exact hi
theorem bc2856:boundaries 2856 packet2856=true:=by decide +kernel
abbrev pl2856 :=packetLookup 2856 packet2856
theorem pl2856OK (v:ℕ)(lo:2856≤v)(hi:v<2868):authentic v (pl2856 v):=by
  apply packet_auth 2856 _ packetOK2856 bc2856 v lo
  change v<2868
  exact hi
theorem bc2868:boundaries 2868 packet2868=true:=by decide +kernel
abbrev pl2868 :=packetLookup 2868 packet2868
theorem pl2868OK (v:ℕ)(lo:2868≤v)(hi:v<2880):authentic v (pl2868 v):=by
  apply packet_auth 2868 _ packetOK2868 bc2868 v lo
  change v<2880
  exact hi
def findFYJ47 (v:ℕ):Column:=(if v<2844 then (if v<2832 then pl2820 v else pl2832 v) else (if v<2856 then pl2844 v else (if v<2868 then pl2856 v else pl2868 v)))
theorem findFYJ47OK (v:ℕ)(lo:2820≤v)(hi:v<2880):authentic v (findFYJ47 v):=by
 unfold findFYJ47
 split
 · split
   · exact pl2820OK v (by omega) (by omega)
   · exact pl2832OK v (by omega) (by omega)
 · split
   · exact pl2844OK v (by omega) (by omega)
   · split
     · exact pl2856OK v (by omega) (by omega)
     · exact pl2868OK v (by omega) (by omega)
#print axioms findFYJ47OK
end A344388.FineRun
