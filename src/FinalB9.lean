import NProd0
import NProd1
import NProd2
import NProd3
import NProd4
import NProd5
import NProd6
import RLeaf02
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.EndToEnd
open PackedTaylor Fixed
def cs9:List Shared.Chan:=[⟨V0pl_9,V0ph_9,V0ml_9,V0mh_9,147573952589676384976,147573952589676386282⟩,⟨V1pl_9,V1ph_9,V1ml_9,V1mh_9,56097132806591091,56097132806592385⟩,⟨V2pl_9,V2ph_9,V2ml_9,V2mh_9,63972433899558,63972433900851⟩,⟨V3pl_9,V3ph_9,V3ml_9,V3mh_9,121588873059,121588874352⟩,⟨V4pl_9,V4ph_9,V4ml_9,V4mh_9,323536090,323537383⟩,⟨V5pl_9,V5ph_9,V5ml_9,V5mh_9,1106812,1108105⟩,⟨V6pl_9,V6ph_9,V6ml_9,V6mh_9,4589,5882⟩]
theorem ok9:Shared.batchPass cs9 r9 (-2872)=true :=by decide +kernel
end A344388.EndToEnd
