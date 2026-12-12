import NumPow818
import StatA0
import StatH0
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.EndToEnd
open PackedTaylor Fixed
def K0pl:Packet Atiles Htiles 0 Direction.pl where
 a:=a0pl
 h:=h0pl
 v:=vc0pl
 ma:=147573952589676385073
 mh:=8406392126386745345694892
 packA:=SA0ple.1
 packH:=SH0ple.1
 massA:=SA0ple.2
 massH:=SH0ple.2
 cap:=by decide +kernel
 prod:=shiftCast818 a0pl h0pl vc0pl p0pl
def K0ph:Packet Atiles Htiles 0 Direction.ph where
 a:=a0ph
 h:=h0ph
 v:=vc0ph
 ma:=147573952589676386365
 mh:=8406392126392834822170008
 packA:=SA0phe.1
 packH:=SH0phe.1
 massA:=SA0phe.2
 massH:=SH0phe.2
 cap:=by decide +kernel
 prod:=shiftCast818 a0ph h0ph vc0ph p0ph
def K0ml:Packet Atiles Htiles 0 Direction.ml where
 a:=a0ml
 h:=h0ml
 v:=vc0ml
 ma:=83
 mh:=8406392126386745345694892
 packA:=SA0mle.1
 packH:=SH0ple.1
 massA:=SA0mle.2
 massH:=SH0ple.2
 cap:=by decide +kernel
 prod:=shiftCast818 a0ml h0ml vc0ml p0ml
def K0mh:Packet Atiles Htiles 0 Direction.mh where
 a:=a0mh
 h:=h0mh
 v:=vc0mh
 ma:=97
 mh:=8406392126392834822170008
 packA:=SA0mhe.1
 packH:=SH0phe.1
 massA:=SA0mhe.2
 massH:=SH0phe.2
 cap:=by decide +kernel
 prod:=shiftCast818 a0mh h0mh vc0mh p0mh
def K0(d:Direction):Packet Atiles Htiles 0 d:=match d with
 | .pl => K0pl
 | .ph => K0ph
 | .ml => K0ml
 | .mh => K0mh
end A344388.EndToEnd
