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
def cs13:List Shared.Chan:=[⟨V0pl_13,V0ph_13,V0ml_13,V0mh_13,147573952589676384976,147573952589676386282⟩,⟨V1pl_13,V1ph_13,V1ml_13,V1mh_13,56097132806591091,56097132806592385⟩,⟨V2pl_13,V2ph_13,V2ml_13,V2mh_13,63972433899558,63972433900851⟩,⟨V3pl_13,V3ph_13,V3ml_13,V3mh_13,121588873059,121588874352⟩,⟨V4pl_13,V4ph_13,V4ml_13,V4mh_13,323536090,323537383⟩,⟨V5pl_13,V5ph_13,V5ml_13,V5mh_13,1106812,1108105⟩,⟨V6pl_13,V6ph_13,V6ml_13,V6mh_13,4589,5882⟩]
theorem ok13:Shared.batchPass cs13 r13 (-2360)=true :=by decide +kernel
end A344388.EndToEnd
