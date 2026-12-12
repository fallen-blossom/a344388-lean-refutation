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
def cs22:List Shared.Chan:=[⟨V0pl_22,V0ph_22,V0ml_22,V0mh_22,147573952589676384976,147573952589676386282⟩,⟨V1pl_22,V1ph_22,V1ml_22,V1mh_22,56097132806591091,56097132806592385⟩,⟨V2pl_22,V2ph_22,V2ml_22,V2mh_22,63972433899558,63972433900851⟩,⟨V3pl_22,V3ph_22,V3ml_22,V3mh_22,121588873059,121588874352⟩,⟨V4pl_22,V4ph_22,V4ml_22,V4mh_22,323536090,323537383⟩,⟨V5pl_22,V5ph_22,V5ml_22,V5mh_22,1106812,1108105⟩,⟨V6pl_22,V6ph_22,V6ml_22,V6mh_22,4589,5882⟩]
theorem ok22:Shared.batchPass cs22 r22 (-1208)=true :=by decide +kernel
end A344388.EndToEnd
