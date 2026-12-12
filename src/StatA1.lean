import Glue818
import LA1mh
import LA1ml
import LA1ph
import LA1pl
import MatchSetA
import NProd1
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.EndToEnd
open PackedTaylor Fixed
theorem SA1pl:assemble (Atiles.map (fun q=>astat q 1 Direction.pl))=(a1pl,56097132806591105):=@glueA Atiles 1 0 Direction.pl a1pl 56097132806591105 rfl LA1pl
theorem SA1ple:pkN (XA Atiles 1 Direction.pl).toArray=a1pl ∧ (∑j∈Finset.range 1293,actualA Direction.pl 1 j)=56097132806591105:=finishA Atiles 1 Direction.pl a1pl 56097132806591105 widthA matchA SA1pl
theorem SA1ph:assemble (Atiles.map (fun q=>astat q 1 Direction.ph))=(a1ph,56097132806592385):=@glueA Atiles 1 1 Direction.ph a1ph 56097132806592385 rfl LA1ph
theorem SA1phe:pkN (XA Atiles 1 Direction.ph).toArray=a1ph ∧ (∑j∈Finset.range 1293,actualA Direction.ph 1 j)=56097132806592385:=finishA Atiles 1 Direction.ph a1ph 56097132806592385 widthA matchA SA1ph
theorem SA1ml:assemble (Atiles.map (fun q=>astat q 1 Direction.ml))=(a1ml,0):=@glueA Atiles 1 2 Direction.ml a1ml 0 rfl LA1ml
theorem SA1mle:pkN (XA Atiles 1 Direction.ml).toArray=a1ml ∧ (∑j∈Finset.range 1293,actualA Direction.ml 1 j)=0:=finishA Atiles 1 Direction.ml a1ml 0 widthA matchA SA1ml
theorem SA1mh:assemble (Atiles.map (fun q=>astat q 1 Direction.mh))=(a1mh,14):=@glueA Atiles 1 3 Direction.mh a1mh 14 rfl LA1mh
theorem SA1mhe:pkN (XA Atiles 1 Direction.mh).toArray=a1mh ∧ (∑j∈Finset.range 1293,actualA Direction.mh 1 j)=14:=finishA Atiles 1 Direction.mh a1mh 14 widthA matchA SA1mh
end A344388.EndToEnd
