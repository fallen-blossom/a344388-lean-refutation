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
def cs7:List Shared.Chan:=[⟨V0pl_7,V0ph_7,V0ml_7,V0mh_7,147573952589676384976,147573952589676386282⟩,⟨V1pl_7,V1ph_7,V1ml_7,V1mh_7,56097132806591091,56097132806592385⟩,⟨V2pl_7,V2ph_7,V2ml_7,V2mh_7,63972433899558,63972433900851⟩,⟨V3pl_7,V3ph_7,V3ml_7,V3mh_7,121588873059,121588874352⟩,⟨V4pl_7,V4ph_7,V4ml_7,V4mh_7,323536090,323537383⟩,⟨V5pl_7,V5ph_7,V5ml_7,V5mh_7,1106812,1108105⟩,⟨V6pl_7,V6ph_7,V6ml_7,V6mh_7,4589,5882⟩]
theorem ok7:Shared.batchPass cs7 r7 (-3128)=true :=by decide +kernel
end A344388.EndToEnd
