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
def cs1:List Shared.Chan:=[⟨V0pl_1,V0ph_1,V0ml_1,V0mh_1,147573952589676384976,147573952589676386282⟩,⟨V1pl_1,V1ph_1,V1ml_1,V1mh_1,56097132806591091,56097132806592385⟩,⟨V2pl_1,V2ph_1,V2ml_1,V2mh_1,63972433899558,63972433900851⟩,⟨V3pl_1,V3ph_1,V3ml_1,V3mh_1,121588873059,121588874352⟩,⟨V4pl_1,V4ph_1,V4ml_1,V4mh_1,323536090,323537383⟩,⟨V5pl_1,V5ph_1,V5ml_1,V5mh_1,1106812,1108105⟩,⟨V6pl_1,V6ph_1,V6ml_1,V6mh_1,4589,5882⟩]
theorem ok1:Shared.batchPass cs1 r1 (-3896)=true :=by decide +kernel
end A344388.EndToEnd
