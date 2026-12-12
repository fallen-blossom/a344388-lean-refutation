import Glue818
import LA3mh
import LA3ml
import LA3ph
import LA3pl
import MatchSetA
import NProd3
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.EndToEnd
open PackedTaylor Fixed
theorem SA3pl:assemble (Atiles.map (fun q=>astat q 3 Direction.pl))=(a3pl,121588873073):=@glueA Atiles 3 0 Direction.pl a3pl 121588873073 rfl LA3pl
theorem SA3ple:pkN (XA Atiles 3 Direction.pl).toArray=a3pl ∧ (∑j∈Finset.range 1293,actualA Direction.pl 3 j)=121588873073:=finishA Atiles 3 Direction.pl a3pl 121588873073 widthA matchA SA3pl
theorem SA3ph:assemble (Atiles.map (fun q=>astat q 3 Direction.ph))=(a3ph,121588874352):=@glueA Atiles 3 1 Direction.ph a3ph 121588874352 rfl LA3ph
theorem SA3phe:pkN (XA Atiles 3 Direction.ph).toArray=a3ph ∧ (∑j∈Finset.range 1293,actualA Direction.ph 3 j)=121588874352:=finishA Atiles 3 Direction.ph a3ph 121588874352 widthA matchA SA3ph
theorem SA3ml:assemble (Atiles.map (fun q=>astat q 3 Direction.ml))=(a3ml,0):=@glueA Atiles 3 2 Direction.ml a3ml 0 rfl LA3ml
theorem SA3mle:pkN (XA Atiles 3 Direction.ml).toArray=a3ml ∧ (∑j∈Finset.range 1293,actualA Direction.ml 3 j)=0:=finishA Atiles 3 Direction.ml a3ml 0 widthA matchA SA3ml
theorem SA3mh:assemble (Atiles.map (fun q=>astat q 3 Direction.mh))=(a3mh,14):=@glueA Atiles 3 3 Direction.mh a3mh 14 rfl LA3mh
theorem SA3mhe:pkN (XA Atiles 3 Direction.mh).toArray=a3mh ∧ (∑j∈Finset.range 1293,actualA Direction.mh 3 j)=14:=finishA Atiles 3 Direction.mh a3mh 14 widthA matchA SA3mh
end A344388.EndToEnd
