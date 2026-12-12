import FGCutRow5220
import FGCutRow6220
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem eqtab120b132:fasttab120b132=tab120b132:=by
 funext k
 unfold fasttab120b132 tab120b132
 generalize k-120=y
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
#print axioms eqtab120b132
end A344388.FineRun
