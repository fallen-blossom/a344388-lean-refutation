import NumPow818
import StatA6
import StatH0
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.EndToEnd
open PackedTaylor Fixed
def K6pl:Packet Atiles Htiles 6 Direction.pl where
 a:=a6pl
 h:=h6pl
 v:=vc6pl
 ma:=4603
 mh:=8406392126386745345694892
 packA:=SA6ple.1
 packH:=SH0ple.1
 massA:=SA6ple.2
 massH:=SH0ple.2
 cap:=by decide +kernel
 prod:=shiftCast818 a6pl h6pl vc6pl p6pl
def K6ph:Packet Atiles Htiles 6 Direction.ph where
 a:=a6ph
 h:=h6ph
 v:=vc6ph
 ma:=5882
 mh:=8406392126392834822170008
 packA:=SA6phe.1
 packH:=SH0phe.1
 massA:=SA6phe.2
 massH:=SH0phe.2
 cap:=by decide +kernel
 prod:=shiftCast818 a6ph h6ph vc6ph p6ph
def K6ml:Packet Atiles Htiles 6 Direction.ml where
 a:=a6ml
 h:=h6ml
 v:=vc6ml
 ma:=0
 mh:=8406392126386745345694892
 packA:=SA6mle.1
 packH:=SH0ple.1
 massA:=SA6mle.2
 massH:=SH0ple.2
 cap:=by decide +kernel
 prod:=shiftCast818 a6ml h6ml vc6ml p6ml
def K6mh:Packet Atiles Htiles 6 Direction.mh where
 a:=a6mh
 h:=h6mh
 v:=vc6mh
 ma:=14
 mh:=8406392126392834822170008
 packA:=SA6mhe.1
 packH:=SH0phe.1
 massA:=SA6mhe.2
 massH:=SH0phe.2
 cap:=by decide +kernel
 prod:=shiftCast818 a6mh h6mh vc6mh p6mh
def K6(d:Direction):Packet Atiles Htiles 6 d:=match d with
 | .pl => K6pl
 | .ph => K6ph
 | .ml => K6ml
 | .mh => K6mh
end A344388.EndToEnd
