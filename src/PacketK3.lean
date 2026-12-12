import NumPow818
import StatA3
import StatH0
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.EndToEnd
open PackedTaylor Fixed
def K3pl:Packet Atiles Htiles 3 Direction.pl where
 a:=a3pl
 h:=h3pl
 v:=vc3pl
 ma:=121588873073
 mh:=8406392126386745345694892
 packA:=SA3ple.1
 packH:=SH0ple.1
 massA:=SA3ple.2
 massH:=SH0ple.2
 cap:=by decide +kernel
 prod:=shiftCast818 a3pl h3pl vc3pl p3pl
def K3ph:Packet Atiles Htiles 3 Direction.ph where
 a:=a3ph
 h:=h3ph
 v:=vc3ph
 ma:=121588874352
 mh:=8406392126392834822170008
 packA:=SA3phe.1
 packH:=SH0phe.1
 massA:=SA3phe.2
 massH:=SH0phe.2
 cap:=by decide +kernel
 prod:=shiftCast818 a3ph h3ph vc3ph p3ph
def K3ml:Packet Atiles Htiles 3 Direction.ml where
 a:=a3ml
 h:=h3ml
 v:=vc3ml
 ma:=0
 mh:=8406392126386745345694892
 packA:=SA3mle.1
 packH:=SH0ple.1
 massA:=SA3mle.2
 massH:=SH0ple.2
 cap:=by decide +kernel
 prod:=shiftCast818 a3ml h3ml vc3ml p3ml
def K3mh:Packet Atiles Htiles 3 Direction.mh where
 a:=a3mh
 h:=h3mh
 v:=vc3mh
 ma:=14
 mh:=8406392126392834822170008
 packA:=SA3mhe.1
 packH:=SH0phe.1
 massA:=SA3mhe.2
 massH:=SH0phe.2
 cap:=by decide +kernel
 prod:=shiftCast818 a3mh h3mh vc3mh p3mh
def K3(d:Direction):Packet Atiles Htiles 3 d:=match d with
 | .pl => K3pl
 | .ph => K3ph
 | .ml => K3ml
 | .mh => K3mh
end A344388.EndToEnd
