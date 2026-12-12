import NumPow818
import StatA1
import StatH0
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.EndToEnd
open PackedTaylor Fixed
def K1pl:Packet Atiles Htiles 1 Direction.pl where
 a:=a1pl
 h:=h1pl
 v:=vc1pl
 ma:=56097132806591105
 mh:=8406392126386745345694892
 packA:=SA1ple.1
 packH:=SH0ple.1
 massA:=SA1ple.2
 massH:=SH0ple.2
 cap:=by decide +kernel
 prod:=shiftCast818 a1pl h1pl vc1pl p1pl
def K1ph:Packet Atiles Htiles 1 Direction.ph where
 a:=a1ph
 h:=h1ph
 v:=vc1ph
 ma:=56097132806592385
 mh:=8406392126392834822170008
 packA:=SA1phe.1
 packH:=SH0phe.1
 massA:=SA1phe.2
 massH:=SH0phe.2
 cap:=by decide +kernel
 prod:=shiftCast818 a1ph h1ph vc1ph p1ph
def K1ml:Packet Atiles Htiles 1 Direction.ml where
 a:=a1ml
 h:=h1ml
 v:=vc1ml
 ma:=0
 mh:=8406392126386745345694892
 packA:=SA1mle.1
 packH:=SH0ple.1
 massA:=SA1mle.2
 massH:=SH0ple.2
 cap:=by decide +kernel
 prod:=shiftCast818 a1ml h1ml vc1ml p1ml
def K1mh:Packet Atiles Htiles 1 Direction.mh where
 a:=a1mh
 h:=h1mh
 v:=vc1mh
 ma:=14
 mh:=8406392126392834822170008
 packA:=SA1mhe.1
 packH:=SH0phe.1
 massA:=SA1mhe.2
 massH:=SH0phe.2
 cap:=by decide +kernel
 prod:=shiftCast818 a1mh h1mh vc1mh p1mh
def K1(d:Direction):Packet Atiles Htiles 1 d:=match d with
 | .pl => K1pl
 | .ph => K1ph
 | .ml => K1ml
 | .mh => K1mh
end A344388.EndToEnd
