import Glue818
import LA2mh
import LA2ml
import LA2ph
import LA2pl
import MatchSetA
import NProd2
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.EndToEnd
open PackedTaylor Fixed
theorem SA2pl:assemble (Atiles.map (fun q=>astat q 2 Direction.pl))=(a2pl,63972433899572):=@glueA Atiles 2 0 Direction.pl a2pl 63972433899572 rfl LA2pl
theorem SA2ple:pkN (XA Atiles 2 Direction.pl).toArray=a2pl ∧ (∑j∈Finset.range 1293,actualA Direction.pl 2 j)=63972433899572:=finishA Atiles 2 Direction.pl a2pl 63972433899572 widthA matchA SA2pl
theorem SA2ph:assemble (Atiles.map (fun q=>astat q 2 Direction.ph))=(a2ph,63972433900851):=@glueA Atiles 2 1 Direction.ph a2ph 63972433900851 rfl LA2ph
theorem SA2phe:pkN (XA Atiles 2 Direction.ph).toArray=a2ph ∧ (∑j∈Finset.range 1293,actualA Direction.ph 2 j)=63972433900851:=finishA Atiles 2 Direction.ph a2ph 63972433900851 widthA matchA SA2ph
theorem SA2ml:assemble (Atiles.map (fun q=>astat q 2 Direction.ml))=(a2ml,0):=@glueA Atiles 2 2 Direction.ml a2ml 0 rfl LA2ml
theorem SA2mle:pkN (XA Atiles 2 Direction.ml).toArray=a2ml ∧ (∑j∈Finset.range 1293,actualA Direction.ml 2 j)=0:=finishA Atiles 2 Direction.ml a2ml 0 widthA matchA SA2ml
theorem SA2mh:assemble (Atiles.map (fun q=>astat q 2 Direction.mh))=(a2mh,14):=@glueA Atiles 2 3 Direction.mh a2mh 14 rfl LA2mh
theorem SA2mhe:pkN (XA Atiles 2 Direction.mh).toArray=a2mh ∧ (∑j∈Finset.range 1293,actualA Direction.mh 2 j)=14:=finishA Atiles 2 Direction.mh a2mh 14 widthA matchA SA2mh
end A344388.EndToEnd
