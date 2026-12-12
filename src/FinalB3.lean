import NProd0
import NProd1
import NProd2
import NProd3
import NProd4
import NProd5
import NProd6
import RLeaf00
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.EndToEnd
open PackedTaylor Fixed
def cs3:List Shared.Chan:=[⟨V0pl_3,V0ph_3,V0ml_3,V0mh_3,147573952589676384976,147573952589676386282⟩,⟨V1pl_3,V1ph_3,V1ml_3,V1mh_3,56097132806591091,56097132806592385⟩,⟨V2pl_3,V2ph_3,V2ml_3,V2mh_3,63972433899558,63972433900851⟩,⟨V3pl_3,V3ph_3,V3ml_3,V3mh_3,121588873059,121588874352⟩,⟨V4pl_3,V4ph_3,V4ml_3,V4mh_3,323536090,323537383⟩,⟨V5pl_3,V5ph_3,V5ml_3,V5mh_3,1106812,1108105⟩,⟨V6pl_3,V6ph_3,V6ml_3,V6mh_3,4589,5882⟩]
theorem ok3:Shared.batchPass cs3 r3 (-3640)=true :=by decide +kernel
end A344388.EndToEnd
