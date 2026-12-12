import NProd0
import NProd1
import NProd2
import NProd3
import NProd4
import NProd5
import NProd6
import RLeaf04
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.EndToEnd
open PackedTaylor Fixed
def cs17:List Shared.Chan:=[⟨V0pl_17,V0ph_17,V0ml_17,V0mh_17,147573952589676384976,147573952589676386282⟩,⟨V1pl_17,V1ph_17,V1ml_17,V1mh_17,56097132806591091,56097132806592385⟩,⟨V2pl_17,V2ph_17,V2ml_17,V2mh_17,63972433899558,63972433900851⟩,⟨V3pl_17,V3ph_17,V3ml_17,V3mh_17,121588873059,121588874352⟩,⟨V4pl_17,V4ph_17,V4ml_17,V4mh_17,323536090,323537383⟩,⟨V5pl_17,V5ph_17,V5ml_17,V5mh_17,1106812,1108105⟩,⟨V6pl_17,V6ph_17,V6ml_17,V6mh_17,4589,5882⟩]
theorem ok17:Shared.batchPass cs17 r17 (-1848)=true :=by decide +kernel
end A344388.EndToEnd
