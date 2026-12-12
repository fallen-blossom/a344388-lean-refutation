import NProd0
import NProd1
import NProd2
import NProd3
import NProd4
import NProd5
import NProd6
import RLeaf04
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.EndToEnd
open PackedTaylor Fixed
def cs16:List Shared.Chan:=[⟨V0pl_16,V0ph_16,V0ml_16,V0mh_16,147573952589676384976,147573952589676386282⟩,⟨V1pl_16,V1ph_16,V1ml_16,V1mh_16,56097132806591091,56097132806592385⟩,⟨V2pl_16,V2ph_16,V2ml_16,V2mh_16,63972433899558,63972433900851⟩,⟨V3pl_16,V3ph_16,V3ml_16,V3mh_16,121588873059,121588874352⟩,⟨V4pl_16,V4ph_16,V4ml_16,V4mh_16,323536090,323537383⟩,⟨V5pl_16,V5ph_16,V5ml_16,V5mh_16,1106812,1108105⟩,⟨V6pl_16,V6ph_16,V6ml_16,V6mh_16,4589,5882⟩]
theorem ok16:Shared.batchPass cs16 r16 (-1976)=true :=by decide +kernel
end A344388.EndToEnd
