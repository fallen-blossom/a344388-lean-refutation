import FGCutRow5340
import FGCutRow6340
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace A344388.FineRun
theorem eqtab240b252:fasttab240b252=tab240b252:=by
 funext k
 unfold fasttab240b252 tab240b252
 generalize k-240=y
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
#print axioms eqtab240b252
end A344388.FineRun
