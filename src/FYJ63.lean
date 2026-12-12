import FXOwner
import FYG63
set_option maxRecDepth 18000
set_option exponentiation.threshold 3000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem bc3780:boundaries 3780 packet3780=true:=by decide +kernel
abbrev pl3780 :=packetLookup 3780 packet3780
theorem pl3780OK (v:ℕ)(lo:3780≤v)(hi:v<3792):authentic v (pl3780 v):=by
  apply packet_auth 3780 _ packetOK3780 bc3780 v lo
  change v<3792
  exact hi
theorem bc3792:boundaries 3792 packet3792=true:=by decide +kernel
abbrev pl3792 :=packetLookup 3792 packet3792
theorem pl3792OK (v:ℕ)(lo:3792≤v)(hi:v<3804):authentic v (pl3792 v):=by
  apply packet_auth 3792 _ packetOK3792 bc3792 v lo
  change v<3804
  exact hi
theorem bc3804:boundaries 3804 packet3804=true:=by decide +kernel
abbrev pl3804 :=packetLookup 3804 packet3804
theorem pl3804OK (v:ℕ)(lo:3804≤v)(hi:v<3816):authentic v (pl3804 v):=by
  apply packet_auth 3804 _ packetOK3804 bc3804 v lo
  change v<3816
  exact hi
theorem bc3816:boundaries 3816 packet3816=true:=by decide +kernel
abbrev pl3816 :=packetLookup 3816 packet3816
theorem pl3816OK (v:ℕ)(lo:3816≤v)(hi:v<3828):authentic v (pl3816 v):=by
  apply packet_auth 3816 _ packetOK3816 bc3816 v lo
  change v<3828
  exact hi
theorem bc3828:boundaries 3828 packet3828=true:=by decide +kernel
abbrev pl3828 :=packetLookup 3828 packet3828
theorem pl3828OK (v:ℕ)(lo:3828≤v)(hi:v<3840):authentic v (pl3828 v):=by
  apply packet_auth 3828 _ packetOK3828 bc3828 v lo
  change v<3840
  exact hi
def findFYJ63 (v:ℕ):Column:=(if v<3804 then (if v<3792 then pl3780 v else pl3792 v) else (if v<3816 then pl3804 v else (if v<3828 then pl3816 v else pl3828 v)))
theorem findFYJ63OK (v:ℕ)(lo:3780≤v)(hi:v<3840):authentic v (findFYJ63 v):=by
 unfold findFYJ63
 split
 · split
   · exact pl3780OK v (by omega) (by omega)
   · exact pl3792OK v (by omega) (by omega)
 · split
   · exact pl3804OK v (by omega) (by omega)
   · split
     · exact pl3816OK v (by omega) (by omega)
     · exact pl3828OK v (by omega) (by omega)
#print axioms findFYJ63OK
end A344388.FineRun
