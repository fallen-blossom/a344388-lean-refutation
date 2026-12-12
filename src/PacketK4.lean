import NumPow818
import StatA4
import StatH0
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.EndToEnd
open PackedTaylor Fixed
def K4pl:Packet Atiles Htiles 4 Direction.pl where
 a:=a4pl
 h:=h4pl
 v:=vc4pl
 ma:=323536104
 mh:=8406392126386745345694892
 packA:=SA4ple.1
 packH:=SH0ple.1
 massA:=SA4ple.2
 massH:=SH0ple.2
 cap:=by decide +kernel
 prod:=shiftCast818 a4pl h4pl vc4pl p4pl
def K4ph:Packet Atiles Htiles 4 Direction.ph where
 a:=a4ph
 h:=h4ph
 v:=vc4ph
 ma:=323537383
 mh:=8406392126392834822170008
 packA:=SA4phe.1
 packH:=SH0phe.1
 massA:=SA4phe.2
 massH:=SH0phe.2
 cap:=by decide +kernel
 prod:=shiftCast818 a4ph h4ph vc4ph p4ph
def K4ml:Packet Atiles Htiles 4 Direction.ml where
 a:=a4ml
 h:=h4ml
 v:=vc4ml
 ma:=0
 mh:=8406392126386745345694892
 packA:=SA4mle.1
 packH:=SH0ple.1
 massA:=SA4mle.2
 massH:=SH0ple.2
 cap:=by decide +kernel
 prod:=shiftCast818 a4ml h4ml vc4ml p4ml
def K4mh:Packet Atiles Htiles 4 Direction.mh where
 a:=a4mh
 h:=h4mh
 v:=vc4mh
 ma:=14
 mh:=8406392126392834822170008
 packA:=SA4mhe.1
 packH:=SH0phe.1
 massA:=SA4mhe.2
 massH:=SH0phe.2
 cap:=by decide +kernel
 prod:=shiftCast818 a4mh h4mh vc4mh p4mh
def K4(d:Direction):Packet Atiles Htiles 4 d:=match d with
 | .pl => K4pl
 | .ph => K4ph
 | .ml => K4ml
 | .mh => K4mh
end A344388.EndToEnd
