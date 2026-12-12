import NumPow818
import StatA5
import StatH0
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.EndToEnd
open PackedTaylor Fixed
def K5pl:Packet Atiles Htiles 5 Direction.pl where
 a:=a5pl
 h:=h5pl
 v:=vc5pl
 ma:=1106826
 mh:=8406392126386745345694892
 packA:=SA5ple.1
 packH:=SH0ple.1
 massA:=SA5ple.2
 massH:=SH0ple.2
 cap:=by decide +kernel
 prod:=shiftCast818 a5pl h5pl vc5pl p5pl
def K5ph:Packet Atiles Htiles 5 Direction.ph where
 a:=a5ph
 h:=h5ph
 v:=vc5ph
 ma:=1108105
 mh:=8406392126392834822170008
 packA:=SA5phe.1
 packH:=SH0phe.1
 massA:=SA5phe.2
 massH:=SH0phe.2
 cap:=by decide +kernel
 prod:=shiftCast818 a5ph h5ph vc5ph p5ph
def K5ml:Packet Atiles Htiles 5 Direction.ml where
 a:=a5ml
 h:=h5ml
 v:=vc5ml
 ma:=0
 mh:=8406392126386745345694892
 packA:=SA5mle.1
 packH:=SH0ple.1
 massA:=SA5mle.2
 massH:=SH0ple.2
 cap:=by decide +kernel
 prod:=shiftCast818 a5ml h5ml vc5ml p5ml
def K5mh:Packet Atiles Htiles 5 Direction.mh where
 a:=a5mh
 h:=h5mh
 v:=vc5mh
 ma:=14
 mh:=8406392126392834822170008
 packA:=SA5mhe.1
 packH:=SH0phe.1
 massA:=SA5mhe.2
 massH:=SH0phe.2
 cap:=by decide +kernel
 prod:=shiftCast818 a5mh h5mh vc5mh p5mh
def K5(d:Direction):Packet Atiles Htiles 5 d:=match d with
 | .pl => K5pl
 | .ph => K5ph
 | .ml => K5ml
 | .mh => K5mh
end A344388.EndToEnd
