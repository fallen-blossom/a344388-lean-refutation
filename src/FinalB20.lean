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
def cs20:List Shared.Chan:=[⟨V0pl_20,V0ph_20,V0ml_20,V0mh_20,147573952589676384976,147573952589676386282⟩,⟨V1pl_20,V1ph_20,V1ml_20,V1mh_20,56097132806591091,56097132806592385⟩,⟨V2pl_20,V2ph_20,V2ml_20,V2mh_20,63972433899558,63972433900851⟩,⟨V3pl_20,V3ph_20,V3ml_20,V3mh_20,121588873059,121588874352⟩,⟨V4pl_20,V4ph_20,V4ml_20,V4mh_20,323536090,323537383⟩,⟨V5pl_20,V5ph_20,V5ml_20,V5mh_20,1106812,1108105⟩,⟨V6pl_20,V6ph_20,V6ml_20,V6mh_20,4589,5882⟩]
theorem ok20:Shared.batchPass cs20 r20 (-1464)=true :=by decide +kernel
end A344388.EndToEnd
