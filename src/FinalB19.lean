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
def cs19:List Shared.Chan:=[⟨V0pl_19,V0ph_19,V0ml_19,V0mh_19,147573952589676384976,147573952589676386282⟩,⟨V1pl_19,V1ph_19,V1ml_19,V1mh_19,56097132806591091,56097132806592385⟩,⟨V2pl_19,V2ph_19,V2ml_19,V2mh_19,63972433899558,63972433900851⟩,⟨V3pl_19,V3ph_19,V3ml_19,V3mh_19,121588873059,121588874352⟩,⟨V4pl_19,V4ph_19,V4ml_19,V4mh_19,323536090,323537383⟩,⟨V5pl_19,V5ph_19,V5ml_19,V5mh_19,1106812,1108105⟩,⟨V6pl_19,V6ph_19,V6ml_19,V6mh_19,4589,5882⟩]
theorem ok19:Shared.batchPass cs19 r19 (-1592)=true :=by decide +kernel
end A344388.EndToEnd
