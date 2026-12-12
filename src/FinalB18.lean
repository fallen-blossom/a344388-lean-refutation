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
def cs18:List Shared.Chan:=[⟨V0pl_18,V0ph_18,V0ml_18,V0mh_18,147573952589676384976,147573952589676386282⟩,⟨V1pl_18,V1ph_18,V1ml_18,V1mh_18,56097132806591091,56097132806592385⟩,⟨V2pl_18,V2ph_18,V2ml_18,V2mh_18,63972433899558,63972433900851⟩,⟨V3pl_18,V3ph_18,V3ml_18,V3mh_18,121588873059,121588874352⟩,⟨V4pl_18,V4ph_18,V4ml_18,V4mh_18,323536090,323537383⟩,⟨V5pl_18,V5ph_18,V5ml_18,V5mh_18,1106812,1108105⟩,⟨V6pl_18,V6ph_18,V6ml_18,V6mh_18,4589,5882⟩]
theorem ok18:Shared.batchPass cs18 r18 (-1720)=true :=by decide +kernel
end A344388.EndToEnd
