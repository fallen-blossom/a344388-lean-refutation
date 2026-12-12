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
def cs0:List Shared.Chan:=[⟨V0pl_0,V0ph_0,V0ml_0,V0mh_0,147573952589676384976,147573952589676386282⟩,⟨V1pl_0,V1ph_0,V1ml_0,V1mh_0,56097132806591091,56097132806592385⟩,⟨V2pl_0,V2ph_0,V2ml_0,V2mh_0,63972433899558,63972433900851⟩,⟨V3pl_0,V3ph_0,V3ml_0,V3mh_0,121588873059,121588874352⟩,⟨V4pl_0,V4ph_0,V4ml_0,V4mh_0,323536090,323537383⟩,⟨V5pl_0,V5ph_0,V5ml_0,V5mh_0,1106812,1108105⟩,⟨V6pl_0,V6ph_0,V6ml_0,V6mh_0,4589,5882⟩]
theorem ok0:Shared.batchPass cs0 r0 (-4024)=true :=by decide +kernel
end A344388.EndToEnd
