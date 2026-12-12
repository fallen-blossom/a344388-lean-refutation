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
def cs2:List Shared.Chan:=[⟨V0pl_2,V0ph_2,V0ml_2,V0mh_2,147573952589676384976,147573952589676386282⟩,⟨V1pl_2,V1ph_2,V1ml_2,V1mh_2,56097132806591091,56097132806592385⟩,⟨V2pl_2,V2ph_2,V2ml_2,V2mh_2,63972433899558,63972433900851⟩,⟨V3pl_2,V3ph_2,V3ml_2,V3mh_2,121588873059,121588874352⟩,⟨V4pl_2,V4ph_2,V4ml_2,V4mh_2,323536090,323537383⟩,⟨V5pl_2,V5ph_2,V5ml_2,V5mh_2,1106812,1108105⟩,⟨V6pl_2,V6ph_2,V6ml_2,V6mh_2,4589,5882⟩]
theorem ok2:Shared.batchPass cs2 r2 (-3768)=true :=by decide +kernel
end A344388.EndToEnd
