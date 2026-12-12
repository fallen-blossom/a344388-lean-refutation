import Glue818
import LA0mh
import LA0ml
import LA0ph
import LA0pl
import MatchSetA
import NProd0
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.EndToEnd
open PackedTaylor Fixed
theorem SA0pl:assemble (Atiles.map (fun q=>astat q 0 Direction.pl))=(a0pl,147573952589676385073):=@glueA Atiles 0 0 Direction.pl a0pl 147573952589676385073 rfl LA0pl
theorem SA0ple:pkN (XA Atiles 0 Direction.pl).toArray=a0pl ∧ (∑j∈Finset.range 1293,actualA Direction.pl 0 j)=147573952589676385073:=finishA Atiles 0 Direction.pl a0pl 147573952589676385073 widthA matchA SA0pl
theorem SA0ph:assemble (Atiles.map (fun q=>astat q 0 Direction.ph))=(a0ph,147573952589676386365):=@glueA Atiles 0 1 Direction.ph a0ph 147573952589676386365 rfl LA0ph
theorem SA0phe:pkN (XA Atiles 0 Direction.ph).toArray=a0ph ∧ (∑j∈Finset.range 1293,actualA Direction.ph 0 j)=147573952589676386365:=finishA Atiles 0 Direction.ph a0ph 147573952589676386365 widthA matchA SA0ph
theorem SA0ml:assemble (Atiles.map (fun q=>astat q 0 Direction.ml))=(a0ml,83):=@glueA Atiles 0 2 Direction.ml a0ml 83 rfl LA0ml
theorem SA0mle:pkN (XA Atiles 0 Direction.ml).toArray=a0ml ∧ (∑j∈Finset.range 1293,actualA Direction.ml 0 j)=83:=finishA Atiles 0 Direction.ml a0ml 83 widthA matchA SA0ml
theorem SA0mh:assemble (Atiles.map (fun q=>astat q 0 Direction.mh))=(a0mh,97):=@glueA Atiles 0 3 Direction.mh a0mh 97 rfl LA0mh
theorem SA0mhe:pkN (XA Atiles 0 Direction.mh).toArray=a0mh ∧ (∑j∈Finset.range 1293,actualA Direction.mh 0 j)=97:=finishA Atiles 0 Direction.mh a0mh 97 widthA matchA SA0mh
end A344388.EndToEnd
