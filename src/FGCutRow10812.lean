import FGCutRow5412
import FGCutRow6412
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem eqtab312b319:fasttab312b319=tab312b319:=by
 funext k
 unfold fasttab312b319 tab312b319
 generalize k-312=y
 cases y with
 | zero => rfl
 | succ y =>
  cases y with
  | zero => rfl
  | succ y =>
   cases y with
   | zero => rfl
   | succ y =>
    cases y with
    | zero => rfl
    | succ y =>
     cases y with
     | zero => rfl
     | succ y =>
      cases y with
      | zero => rfl
      | succ y =>
       cases y with
       | zero => rfl
       | succ y =>
        rfl
#print axioms eqtab312b319
end A344388.FineRun
