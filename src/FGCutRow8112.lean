import FGCutRow7549
import FGCutRow7553
import FGCutRow7557
import FGCutRow7561
import FGCutRow7565
import FGCutRow7569
import FGCutRow7573
import FGCutRow7577
import FGCutRow7581
import FGCutRow7585
import FGCutRow7589
import FGCutRow7593
set_option maxRecDepth 24000
set_option maxHeartbeats 0
namespace A344388.FineRun
open A344388.FinalFine A344388.High A344388.Low A344388.PackedTaylor Real Finset
theorem farGate449r453 (p:ℕ)(l:449≤p)(r:p<453):allFastGate p=true:=FineShared.extract allFastGate 449 4 p fullFlag449 l r
theorem farGate453r457 (p:ℕ)(l:453≤p)(r:p<457):allFastGate p=true:=FineShared.extract allFastGate 453 4 p fullFlag453 l r
theorem farGate457r461 (p:ℕ)(l:457≤p)(r:p<461):allFastGate p=true:=FineShared.extract allFastGate 457 4 p fullFlag457 l r
theorem farGate461r465 (p:ℕ)(l:461≤p)(r:p<465):allFastGate p=true:=FineShared.extract allFastGate 461 4 p fullFlag461 l r
theorem farGate465r469 (p:ℕ)(l:465≤p)(r:p<469):allFastGate p=true:=FineShared.extract allFastGate 465 4 p fullFlag465 l r
theorem farGate469r473 (p:ℕ)(l:469≤p)(r:p<473):allFastGate p=true:=FineShared.extract allFastGate 469 4 p fullFlag469 l r
theorem farGate473r477 (p:ℕ)(l:473≤p)(r:p<477):allFastGate p=true:=FineShared.extract allFastGate 473 4 p fullFlag473 l r
theorem farGate477r481 (p:ℕ)(l:477≤p)(r:p<481):allFastGate p=true:=FineShared.extract allFastGate 477 4 p fullFlag477 l r
theorem farGate481r485 (p:ℕ)(l:481≤p)(r:p<485):allFastGate p=true:=FineShared.extract allFastGate 481 4 p fullFlag481 l r
theorem farGate485r489 (p:ℕ)(l:485≤p)(r:p<489):allFastGate p=true:=FineShared.extract allFastGate 485 4 p fullFlag485 l r
theorem farGate489r493 (p:ℕ)(l:489≤p)(r:p<493):allFastGate p=true:=FineShared.extract allFastGate 489 4 p fullFlag489 l r
theorem farGate493r497 (p:ℕ)(l:493≤p)(r:p<497):allFastGate p=true:=FineShared.extract allFastGate 493 4 p fullFlag493 l r
theorem farGate453r461 (p:ℕ)(l:453≤p)(r:p<461):allFastGate p=true:=by
 by_cases h:p<457
 · exact farGate453r457 p l h
 · exact farGate457r461 p (by omega) r
theorem farGate449r461 (p:ℕ)(l:449≤p)(r:p<461):allFastGate p=true:=by
 by_cases h:p<453
 · exact farGate449r453 p l h
 · exact farGate453r461 p (by omega) r
theorem farGate465r473 (p:ℕ)(l:465≤p)(r:p<473):allFastGate p=true:=by
 by_cases h:p<469
 · exact farGate465r469 p l h
 · exact farGate469r473 p (by omega) r
theorem farGate461r473 (p:ℕ)(l:461≤p)(r:p<473):allFastGate p=true:=by
 by_cases h:p<465
 · exact farGate461r465 p l h
 · exact farGate465r473 p (by omega) r
theorem farGate449r473 (p:ℕ)(l:449≤p)(r:p<473):allFastGate p=true:=by
 by_cases h:p<461
 · exact farGate449r461 p l h
 · exact farGate461r473 p (by omega) r
theorem farGate477r485 (p:ℕ)(l:477≤p)(r:p<485):allFastGate p=true:=by
 by_cases h:p<481
 · exact farGate477r481 p l h
 · exact farGate481r485 p (by omega) r
theorem farGate473r485 (p:ℕ)(l:473≤p)(r:p<485):allFastGate p=true:=by
 by_cases h:p<477
 · exact farGate473r477 p l h
 · exact farGate477r485 p (by omega) r
theorem farGate489r497 (p:ℕ)(l:489≤p)(r:p<497):allFastGate p=true:=by
 by_cases h:p<493
 · exact farGate489r493 p l h
 · exact farGate493r497 p (by omega) r
theorem farGate485r497 (p:ℕ)(l:485≤p)(r:p<497):allFastGate p=true:=by
 by_cases h:p<489
 · exact farGate485r489 p l h
 · exact farGate489r497 p (by omega) r
theorem farGate473r497 (p:ℕ)(l:473≤p)(r:p<497):allFastGate p=true:=by
 by_cases h:p<485
 · exact farGate473r485 p l h
 · exact farGate485r497 p (by omega) r
theorem farGate449r497 (p:ℕ)(l:449≤p)(r:p<497):allFastGate p=true:=by
 by_cases h:p<473
 · exact farGate449r473 p l h
 · exact farGate473r497 p (by omega) r
#print axioms farGate449r497
end A344388.FineRun
