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
def cs11:List Shared.Chan:=[⟨V0pl_11,V0ph_11,V0ml_11,V0mh_11,147573952589676384976,147573952589676386282⟩,⟨V1pl_11,V1ph_11,V1ml_11,V1mh_11,56097132806591091,56097132806592385⟩,⟨V2pl_11,V2ph_11,V2ml_11,V2mh_11,63972433899558,63972433900851⟩,⟨V3pl_11,V3ph_11,V3ml_11,V3mh_11,121588873059,121588874352⟩,⟨V4pl_11,V4ph_11,V4ml_11,V4mh_11,323536090,323537383⟩,⟨V5pl_11,V5ph_11,V5ml_11,V5mh_11,1106812,1108105⟩,⟨V6pl_11,V6ph_11,V6ml_11,V6mh_11,4589,5882⟩]
theorem ok11:Shared.batchPass cs11 r11 (-2616)=true :=by decide +kernel
end A344388.EndToEnd
