import FGCutRow5208
import FGCutRow6208
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem eqtab108b120:fasttab108b120=tab108b120:=by
 funext k
 unfold fasttab108b120 tab108b120
 generalize k-108=y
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
#print axioms eqtab108b120
end A344388.FineRun
