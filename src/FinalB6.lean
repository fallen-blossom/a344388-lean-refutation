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
def cs6:List Shared.Chan:=[⟨V0pl_6,V0ph_6,V0ml_6,V0mh_6,147573952589676384976,147573952589676386282⟩,⟨V1pl_6,V1ph_6,V1ml_6,V1mh_6,56097132806591091,56097132806592385⟩,⟨V2pl_6,V2ph_6,V2ml_6,V2mh_6,63972433899558,63972433900851⟩,⟨V3pl_6,V3ph_6,V3ml_6,V3mh_6,121588873059,121588874352⟩,⟨V4pl_6,V4ph_6,V4ml_6,V4mh_6,323536090,323537383⟩,⟨V5pl_6,V5ph_6,V5ml_6,V5mh_6,1106812,1108105⟩,⟨V6pl_6,V6ph_6,V6ml_6,V6mh_6,4589,5882⟩]
theorem ok6:Shared.batchPass cs6 r6 (-3256)=true :=by decide +kernel
end A344388.EndToEnd
