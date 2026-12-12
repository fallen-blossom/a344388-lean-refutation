import Glue818
import LA6mh
import LA6ml
import LA6ph
import LA6pl
import MatchSetA
import NProd6
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.EndToEnd
open PackedTaylor Fixed
theorem SA6pl:assemble (Atiles.map (fun q=>astat q 6 Direction.pl))=(a6pl,4603):=@glueA Atiles 6 0 Direction.pl a6pl 4603 rfl LA6pl
theorem SA6ple:pkN (XA Atiles 6 Direction.pl).toArray=a6pl ∧ (∑j∈Finset.range 1293,actualA Direction.pl 6 j)=4603:=finishA Atiles 6 Direction.pl a6pl 4603 widthA matchA SA6pl
theorem SA6ph:assemble (Atiles.map (fun q=>astat q 6 Direction.ph))=(a6ph,5882):=@glueA Atiles 6 1 Direction.ph a6ph 5882 rfl LA6ph
theorem SA6phe:pkN (XA Atiles 6 Direction.ph).toArray=a6ph ∧ (∑j∈Finset.range 1293,actualA Direction.ph 6 j)=5882:=finishA Atiles 6 Direction.ph a6ph 5882 widthA matchA SA6ph
theorem SA6ml:assemble (Atiles.map (fun q=>astat q 6 Direction.ml))=(a6ml,0):=@glueA Atiles 6 2 Direction.ml a6ml 0 rfl LA6ml
theorem SA6mle:pkN (XA Atiles 6 Direction.ml).toArray=a6ml ∧ (∑j∈Finset.range 1293,actualA Direction.ml 6 j)=0:=finishA Atiles 6 Direction.ml a6ml 0 widthA matchA SA6ml
theorem SA6mh:assemble (Atiles.map (fun q=>astat q 6 Direction.mh))=(a6mh,14):=@glueA Atiles 6 3 Direction.mh a6mh 14 rfl LA6mh
theorem SA6mhe:pkN (XA Atiles 6 Direction.mh).toArray=a6mh ∧ (∑j∈Finset.range 1293,actualA Direction.mh 6 j)=14:=finishA Atiles 6 Direction.mh a6mh 14 widthA matchA SA6mh
end A344388.EndToEnd
