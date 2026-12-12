import Glue818
import LA5mh
import LA5ml
import LA5ph
import LA5pl
import MatchSetA
import NProd5
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.EndToEnd
open PackedTaylor Fixed
theorem SA5pl:assemble (Atiles.map (fun q=>astat q 5 Direction.pl))=(a5pl,1106826):=@glueA Atiles 5 0 Direction.pl a5pl 1106826 rfl LA5pl
theorem SA5ple:pkN (XA Atiles 5 Direction.pl).toArray=a5pl ∧ (∑j∈Finset.range 1293,actualA Direction.pl 5 j)=1106826:=finishA Atiles 5 Direction.pl a5pl 1106826 widthA matchA SA5pl
theorem SA5ph:assemble (Atiles.map (fun q=>astat q 5 Direction.ph))=(a5ph,1108105):=@glueA Atiles 5 1 Direction.ph a5ph 1108105 rfl LA5ph
theorem SA5phe:pkN (XA Atiles 5 Direction.ph).toArray=a5ph ∧ (∑j∈Finset.range 1293,actualA Direction.ph 5 j)=1108105:=finishA Atiles 5 Direction.ph a5ph 1108105 widthA matchA SA5ph
theorem SA5ml:assemble (Atiles.map (fun q=>astat q 5 Direction.ml))=(a5ml,0):=@glueA Atiles 5 2 Direction.ml a5ml 0 rfl LA5ml
theorem SA5mle:pkN (XA Atiles 5 Direction.ml).toArray=a5ml ∧ (∑j∈Finset.range 1293,actualA Direction.ml 5 j)=0:=finishA Atiles 5 Direction.ml a5ml 0 widthA matchA SA5ml
theorem SA5mh:assemble (Atiles.map (fun q=>astat q 5 Direction.mh))=(a5mh,14):=@glueA Atiles 5 3 Direction.mh a5mh 14 rfl LA5mh
theorem SA5mhe:pkN (XA Atiles 5 Direction.mh).toArray=a5mh ∧ (∑j∈Finset.range 1293,actualA Direction.mh 5 j)=14:=finishA Atiles 5 Direction.mh a5mh 14 widthA matchA SA5mh
end A344388.EndToEnd
