import Glue818
import LA4mh
import LA4ml
import LA4ph
import LA4pl
import MatchSetA
import NProd4
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.EndToEnd
open PackedTaylor Fixed
theorem SA4pl:assemble (Atiles.map (fun q=>astat q 4 Direction.pl))=(a4pl,323536104):=@glueA Atiles 4 0 Direction.pl a4pl 323536104 rfl LA4pl
theorem SA4ple:pkN (XA Atiles 4 Direction.pl).toArray=a4pl ∧ (∑j∈Finset.range 1293,actualA Direction.pl 4 j)=323536104:=finishA Atiles 4 Direction.pl a4pl 323536104 widthA matchA SA4pl
theorem SA4ph:assemble (Atiles.map (fun q=>astat q 4 Direction.ph))=(a4ph,323537383):=@glueA Atiles 4 1 Direction.ph a4ph 323537383 rfl LA4ph
theorem SA4phe:pkN (XA Atiles 4 Direction.ph).toArray=a4ph ∧ (∑j∈Finset.range 1293,actualA Direction.ph 4 j)=323537383:=finishA Atiles 4 Direction.ph a4ph 323537383 widthA matchA SA4ph
theorem SA4ml:assemble (Atiles.map (fun q=>astat q 4 Direction.ml))=(a4ml,0):=@glueA Atiles 4 2 Direction.ml a4ml 0 rfl LA4ml
theorem SA4mle:pkN (XA Atiles 4 Direction.ml).toArray=a4ml ∧ (∑j∈Finset.range 1293,actualA Direction.ml 4 j)=0:=finishA Atiles 4 Direction.ml a4ml 0 widthA matchA SA4ml
theorem SA4mh:assemble (Atiles.map (fun q=>astat q 4 Direction.mh))=(a4mh,14):=@glueA Atiles 4 3 Direction.mh a4mh 14 rfl LA4mh
theorem SA4mhe:pkN (XA Atiles 4 Direction.mh).toArray=a4mh ∧ (∑j∈Finset.range 1293,actualA Direction.mh 4 j)=14:=finishA Atiles 4 Direction.mh a4mh 14 widthA matchA SA4mh
end A344388.EndToEnd
