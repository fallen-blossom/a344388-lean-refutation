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
def cs25:List Shared.Chan:=[⟨V0pl_25,V0ph_25,V0ml_25,V0mh_25,147573952589676384976,147573952589676386282⟩,⟨V1pl_25,V1ph_25,V1ml_25,V1mh_25,56097132806591091,56097132806592385⟩,⟨V2pl_25,V2ph_25,V2ml_25,V2mh_25,63972433899558,63972433900851⟩,⟨V3pl_25,V3ph_25,V3ml_25,V3mh_25,121588873059,121588874352⟩,⟨V4pl_25,V4ph_25,V4ml_25,V4mh_25,323536090,323537383⟩,⟨V5pl_25,V5ph_25,V5ml_25,V5mh_25,1106812,1108105⟩,⟨V6pl_25,V6ph_25,V6ml_25,V6mh_25,4589,5882⟩]
theorem ok25:Shared.batchPass cs25 r25 (-824)=true :=by decide +kernel
end A344388.EndToEnd
