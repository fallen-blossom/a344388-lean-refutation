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
def cs12:List Shared.Chan:=[⟨V0pl_12,V0ph_12,V0ml_12,V0mh_12,147573952589676384976,147573952589676386282⟩,⟨V1pl_12,V1ph_12,V1ml_12,V1mh_12,56097132806591091,56097132806592385⟩,⟨V2pl_12,V2ph_12,V2ml_12,V2mh_12,63972433899558,63972433900851⟩,⟨V3pl_12,V3ph_12,V3ml_12,V3mh_12,121588873059,121588874352⟩,⟨V4pl_12,V4ph_12,V4ml_12,V4mh_12,323536090,323537383⟩,⟨V5pl_12,V5ph_12,V5ml_12,V5mh_12,1106812,1108105⟩,⟨V6pl_12,V6ph_12,V6ml_12,V6mh_12,4589,5882⟩]
theorem ok12:Shared.batchPass cs12 r12 (-2488)=true :=by decide +kernel
end A344388.EndToEnd
