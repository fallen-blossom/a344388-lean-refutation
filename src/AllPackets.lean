import PacketK0
import PacketK1
import PacketK2
import PacketK3
import PacketK4
import PacketK5
import PacketK6
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.EndToEnd
open PackedTaylor Fixed
def globalPacket (k:Fin 7)(d:Direction):Packet Atiles Htiles k.val d:=
 match k with
 | ⟨0,_⟩ => K0 d
 | ⟨1,_⟩ => K1 d
 | ⟨2,_⟩ => K2 d
 | ⟨3,_⟩ => K3 d
 | ⟨4,_⟩ => K4 d
 | ⟨5,_⟩ => K5 d
 | ⟨6,_⟩ => K6 d
 | ⟨q+7,h⟩ => False.elim (by omega)
end A344388.EndToEnd
