import NProd0
import NProd1
import NProd2
import NProd3
import NProd4
import NProd5
import NProd6
import RLeaf03
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.EndToEnd
open PackedTaylor Fixed
def cs14:List Shared.Chan:=[⟨V0pl_14,V0ph_14,V0ml_14,V0mh_14,147573952589676384976,147573952589676386282⟩,⟨V1pl_14,V1ph_14,V1ml_14,V1mh_14,56097132806591091,56097132806592385⟩,⟨V2pl_14,V2ph_14,V2ml_14,V2mh_14,63972433899558,63972433900851⟩,⟨V3pl_14,V3ph_14,V3ml_14,V3mh_14,121588873059,121588874352⟩,⟨V4pl_14,V4ph_14,V4ml_14,V4mh_14,323536090,323537383⟩,⟨V5pl_14,V5ph_14,V5ml_14,V5mh_14,1106812,1108105⟩,⟨V6pl_14,V6ph_14,V6ml_14,V6mh_14,4589,5882⟩]
theorem ok14:Shared.batchPass cs14 r14 (-2232)=true :=by decide +kernel
end A344388.EndToEnd
