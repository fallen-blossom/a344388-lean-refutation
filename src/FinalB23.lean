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
def cs23:List Shared.Chan:=[⟨V0pl_23,V0ph_23,V0ml_23,V0mh_23,147573952589676384976,147573952589676386282⟩,⟨V1pl_23,V1ph_23,V1ml_23,V1mh_23,56097132806591091,56097132806592385⟩,⟨V2pl_23,V2ph_23,V2ml_23,V2mh_23,63972433899558,63972433900851⟩,⟨V3pl_23,V3ph_23,V3ml_23,V3mh_23,121588873059,121588874352⟩,⟨V4pl_23,V4ph_23,V4ml_23,V4mh_23,323536090,323537383⟩,⟨V5pl_23,V5ph_23,V5ml_23,V5mh_23,1106812,1108105⟩,⟨V6pl_23,V6ph_23,V6ml_23,V6mh_23,4589,5882⟩]
theorem ok23:Shared.batchPass cs23 r23 (-1080)=true :=by decide +kernel
end A344388.EndToEnd
