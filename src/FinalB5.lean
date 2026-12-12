import NProd0
import NProd1
import NProd2
import NProd3
import NProd4
import NProd5
import NProd6
import RLeaf01
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.EndToEnd
open PackedTaylor Fixed
def cs5:List Shared.Chan:=[⟨V0pl_5,V0ph_5,V0ml_5,V0mh_5,147573952589676384976,147573952589676386282⟩,⟨V1pl_5,V1ph_5,V1ml_5,V1mh_5,56097132806591091,56097132806592385⟩,⟨V2pl_5,V2ph_5,V2ml_5,V2mh_5,63972433899558,63972433900851⟩,⟨V3pl_5,V3ph_5,V3ml_5,V3mh_5,121588873059,121588874352⟩,⟨V4pl_5,V4ph_5,V4ml_5,V4mh_5,323536090,323537383⟩,⟨V5pl_5,V5ph_5,V5ml_5,V5mh_5,1106812,1108105⟩,⟨V6pl_5,V6ph_5,V6ml_5,V6mh_5,4589,5882⟩]
theorem ok5:Shared.batchPass cs5 r5 (-3384)=true :=by decide +kernel
end A344388.EndToEnd
