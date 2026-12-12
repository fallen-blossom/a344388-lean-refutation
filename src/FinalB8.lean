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
def cs8:List Shared.Chan:=[⟨V0pl_8,V0ph_8,V0ml_8,V0mh_8,147573952589676384976,147573952589676386282⟩,⟨V1pl_8,V1ph_8,V1ml_8,V1mh_8,56097132806591091,56097132806592385⟩,⟨V2pl_8,V2ph_8,V2ml_8,V2mh_8,63972433899558,63972433900851⟩,⟨V3pl_8,V3ph_8,V3ml_8,V3mh_8,121588873059,121588874352⟩,⟨V4pl_8,V4ph_8,V4ml_8,V4mh_8,323536090,323537383⟩,⟨V5pl_8,V5ph_8,V5ml_8,V5mh_8,1106812,1108105⟩,⟨V6pl_8,V6ph_8,V6ml_8,V6mh_8,4589,5882⟩]
theorem ok8:Shared.batchPass cs8 r8 (-3000)=true :=by decide +kernel
end A344388.EndToEnd
