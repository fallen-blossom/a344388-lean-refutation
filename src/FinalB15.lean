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
def cs15:List Shared.Chan:=[⟨V0pl_15,V0ph_15,V0ml_15,V0mh_15,147573952589676384976,147573952589676386282⟩,⟨V1pl_15,V1ph_15,V1ml_15,V1mh_15,56097132806591091,56097132806592385⟩,⟨V2pl_15,V2ph_15,V2ml_15,V2mh_15,63972433899558,63972433900851⟩,⟨V3pl_15,V3ph_15,V3ml_15,V3mh_15,121588873059,121588874352⟩,⟨V4pl_15,V4ph_15,V4ml_15,V4mh_15,323536090,323537383⟩,⟨V5pl_15,V5ph_15,V5ml_15,V5mh_15,1106812,1108105⟩,⟨V6pl_15,V6ph_15,V6ml_15,V6mh_15,4589,5882⟩]
theorem ok15:Shared.batchPass cs15 r15 (-2104)=true :=by decide +kernel
end A344388.EndToEnd
