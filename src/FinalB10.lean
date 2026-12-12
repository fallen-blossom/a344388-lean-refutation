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
def cs10:List Shared.Chan:=[⟨V0pl_10,V0ph_10,V0ml_10,V0mh_10,147573952589676384976,147573952589676386282⟩,⟨V1pl_10,V1ph_10,V1ml_10,V1mh_10,56097132806591091,56097132806592385⟩,⟨V2pl_10,V2ph_10,V2ml_10,V2mh_10,63972433899558,63972433900851⟩,⟨V3pl_10,V3ph_10,V3ml_10,V3mh_10,121588873059,121588874352⟩,⟨V4pl_10,V4ph_10,V4ml_10,V4mh_10,323536090,323537383⟩,⟨V5pl_10,V5ph_10,V5ml_10,V5mh_10,1106812,1108105⟩,⟨V6pl_10,V6ph_10,V6ml_10,V6mh_10,4589,5882⟩]
theorem ok10:Shared.batchPass cs10 r10 (-2744)=true :=by decide +kernel
end A344388.EndToEnd
