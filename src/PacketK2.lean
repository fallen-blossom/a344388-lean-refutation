import NumPow818
import StatA2
import StatH0
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.EndToEnd
open PackedTaylor Fixed
def K2pl:Packet Atiles Htiles 2 Direction.pl where
 a:=a2pl
 h:=h2pl
 v:=vc2pl
 ma:=63972433899572
 mh:=8406392126386745345694892
 packA:=SA2ple.1
 packH:=SH0ple.1
 massA:=SA2ple.2
 massH:=SH0ple.2
 cap:=by decide +kernel
 prod:=shiftCast818 a2pl h2pl vc2pl p2pl
def K2ph:Packet Atiles Htiles 2 Direction.ph where
 a:=a2ph
 h:=h2ph
 v:=vc2ph
 ma:=63972433900851
 mh:=8406392126392834822170008
 packA:=SA2phe.1
 packH:=SH0phe.1
 massA:=SA2phe.2
 massH:=SH0phe.2
 cap:=by decide +kernel
 prod:=shiftCast818 a2ph h2ph vc2ph p2ph
def K2ml:Packet Atiles Htiles 2 Direction.ml where
 a:=a2ml
 h:=h2ml
 v:=vc2ml
 ma:=0
 mh:=8406392126386745345694892
 packA:=SA2mle.1
 packH:=SH0ple.1
 massA:=SA2mle.2
 massH:=SH0ple.2
 cap:=by decide +kernel
 prod:=shiftCast818 a2ml h2ml vc2ml p2ml
def K2mh:Packet Atiles Htiles 2 Direction.mh where
 a:=a2mh
 h:=h2mh
 v:=vc2mh
 ma:=14
 mh:=8406392126392834822170008
 packA:=SA2mhe.1
 packH:=SH0phe.1
 massA:=SA2mhe.2
 massH:=SH0phe.2
 cap:=by decide +kernel
 prod:=shiftCast818 a2mh h2mh vc2mh p2mh
def K2(d:Direction):Packet Atiles Htiles 2 d:=match d with
 | .pl => K2pl
 | .ph => K2ph
 | .ml => K2ml
 | .mh => K2mh
end A344388.EndToEnd
