import NProd0
import NProd1
import NProd2
import NProd3
import NProd4
import NProd5
import NProd6
import RLeaf05
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.EndToEnd
open PackedTaylor Fixed
def cs21:List Shared.Chan:=[⟨V0pl_21,V0ph_21,V0ml_21,V0mh_21,147573952589676384976,147573952589676386282⟩,⟨V1pl_21,V1ph_21,V1ml_21,V1mh_21,56097132806591091,56097132806592385⟩,⟨V2pl_21,V2ph_21,V2ml_21,V2mh_21,63972433899558,63972433900851⟩,⟨V3pl_21,V3ph_21,V3ml_21,V3mh_21,121588873059,121588874352⟩,⟨V4pl_21,V4ph_21,V4ml_21,V4mh_21,323536090,323537383⟩,⟨V5pl_21,V5ph_21,V5ml_21,V5mh_21,1106812,1108105⟩,⟨V6pl_21,V6ph_21,V6ml_21,V6mh_21,4589,5882⟩]
theorem ok21:Shared.batchPass cs21 r21 (-1336)=true :=by decide +kernel
end A344388.EndToEnd
