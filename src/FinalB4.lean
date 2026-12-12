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
def cs4:List Shared.Chan:=[⟨V0pl_4,V0ph_4,V0ml_4,V0mh_4,147573952589676384976,147573952589676386282⟩,⟨V1pl_4,V1ph_4,V1ml_4,V1mh_4,56097132806591091,56097132806592385⟩,⟨V2pl_4,V2ph_4,V2ml_4,V2mh_4,63972433899558,63972433900851⟩,⟨V3pl_4,V3ph_4,V3ml_4,V3mh_4,121588873059,121588874352⟩,⟨V4pl_4,V4ph_4,V4ml_4,V4mh_4,323536090,323537383⟩,⟨V5pl_4,V5ph_4,V5ml_4,V5mh_4,1106812,1108105⟩,⟨V6pl_4,V6ph_4,V6ml_4,V6mh_4,4589,5882⟩]
theorem ok4:Shared.batchPass cs4 r4 (-3512)=true :=by decide +kernel
end A344388.EndToEnd
