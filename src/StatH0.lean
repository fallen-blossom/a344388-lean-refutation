import Glue818
import LH0ph
import LH0pl
import MatchSetH
import NProd0
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.EndToEnd
open PackedTaylor Fixed
theorem SH0pl:assemble (Htiles.map (fun q=>hstat q Direction.pl))=(h0pl,8406392126386745345694892):=@glueH Htiles 0 Direction.pl h0pl 8406392126386745345694892 rfl LH0pl
theorem SH0ple:pkN (XH Htiles Direction.pl).toArray.reverse=h0pl ∧ (∑j∈Finset.range 2110,actualH Direction.pl j)=8406392126386745345694892:=finishH Htiles Direction.pl h0pl 8406392126386745345694892 widthH matchH SH0pl
theorem SH0ph:assemble (Htiles.map (fun q=>hstat q Direction.ph))=(h0ph,8406392126392834822170008):=@glueH Htiles 1 Direction.ph h0ph 8406392126392834822170008 rfl LH0ph
theorem SH0phe:pkN (XH Htiles Direction.ph).toArray.reverse=h0ph ∧ (∑j∈Finset.range 2110,actualH Direction.ph j)=8406392126392834822170008:=finishH Htiles Direction.ph h0ph 8406392126392834822170008 widthH matchH SH0ph
end A344388.EndToEnd
