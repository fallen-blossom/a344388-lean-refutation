import FGCutRow5160
import FGCutRow6160
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem eqtab60b72:fasttab60b72=tab60b72:=by
 funext k
 unfold fasttab60b72 tab60b72
 generalize k-60=y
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
#print axioms eqtab60b72
end A344388.FineRun
