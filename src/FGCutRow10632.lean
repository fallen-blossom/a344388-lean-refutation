import FGCutRow5232
import FGCutRow6232
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem eqtab132b144:fasttab132b144=tab132b144:=by
 funext k
 unfold fasttab132b144 tab132b144
 generalize k-132=y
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
#print axioms eqtab132b144
end A344388.FineRun
