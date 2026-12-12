import NProd0
import NProd1
import NProd2
import NProd3
import NProd4
import NProd5
import NProd6
import RLeaf06
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.EndToEnd
open PackedTaylor Fixed
def cs24:List Shared.Chan:=[⟨V0pl_24,V0ph_24,V0ml_24,V0mh_24,147573952589676384976,147573952589676386282⟩,⟨V1pl_24,V1ph_24,V1ml_24,V1mh_24,56097132806591091,56097132806592385⟩,⟨V2pl_24,V2ph_24,V2ml_24,V2mh_24,63972433899558,63972433900851⟩,⟨V3pl_24,V3ph_24,V3ml_24,V3mh_24,121588873059,121588874352⟩,⟨V4pl_24,V4ph_24,V4ml_24,V4mh_24,323536090,323537383⟩,⟨V5pl_24,V5ph_24,V5ml_24,V5mh_24,1106812,1108105⟩,⟨V6pl_24,V6ph_24,V6ml_24,V6mh_24,4589,5882⟩]
theorem ok24:Shared.batchPass cs24 r24 (-952)=true :=by decide +kernel
end A344388.EndToEnd
