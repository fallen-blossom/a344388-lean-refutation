import FGCutRow7645
import FGCutRow7649
import FGCutRow7653
import FGCutRow7657
import FGCutRow7661
import FGCutRow7665
import FGCutRow7669
import FGCutRow7673
import FGCutRow7677
import FGCutRow7681
import FGCutRow7685
import FGCutRow7689
set_option maxRecDepth 24000
set_option maxHeartbeats 0
namespace A344388.FineRun
open A344388.FinalFine A344388.High A344388.Low A344388.PackedTaylor Real Finset
theorem farGate545r549 (p:ℕ)(l:545≤p)(r:p<549):allFastGate p=true:=FineShared.extract allFastGate 545 4 p fullFlag545 l r
theorem farGate549r553 (p:ℕ)(l:549≤p)(r:p<553):allFastGate p=true:=FineShared.extract allFastGate 549 4 p fullFlag549 l r
theorem farGate553r557 (p:ℕ)(l:553≤p)(r:p<557):allFastGate p=true:=FineShared.extract allFastGate 553 4 p fullFlag553 l r
theorem farGate557r561 (p:ℕ)(l:557≤p)(r:p<561):allFastGate p=true:=FineShared.extract allFastGate 557 4 p fullFlag557 l r
theorem farGate561r565 (p:ℕ)(l:561≤p)(r:p<565):allFastGate p=true:=FineShared.extract allFastGate 561 4 p fullFlag561 l r
theorem farGate565r569 (p:ℕ)(l:565≤p)(r:p<569):allFastGate p=true:=FineShared.extract allFastGate 565 4 p fullFlag565 l r
theorem farGate569r573 (p:ℕ)(l:569≤p)(r:p<573):allFastGate p=true:=FineShared.extract allFastGate 569 4 p fullFlag569 l r
theorem farGate573r577 (p:ℕ)(l:573≤p)(r:p<577):allFastGate p=true:=FineShared.extract allFastGate 573 4 p fullFlag573 l r
theorem farGate577r581 (p:ℕ)(l:577≤p)(r:p<581):allFastGate p=true:=FineShared.extract allFastGate 577 4 p fullFlag577 l r
theorem farGate581r585 (p:ℕ)(l:581≤p)(r:p<585):allFastGate p=true:=FineShared.extract allFastGate 581 4 p fullFlag581 l r
theorem farGate585r589 (p:ℕ)(l:585≤p)(r:p<589):allFastGate p=true:=FineShared.extract allFastGate 585 4 p fullFlag585 l r
theorem farGate589r593 (p:ℕ)(l:589≤p)(r:p<593):allFastGate p=true:=FineShared.extract allFastGate 589 4 p fullFlag589 l r
theorem farGate549r557 (p:ℕ)(l:549≤p)(r:p<557):allFastGate p=true:=by
 by_cases h:p<553
 · exact farGate549r553 p l h
 · exact farGate553r557 p (by omega) r
theorem farGate545r557 (p:ℕ)(l:545≤p)(r:p<557):allFastGate p=true:=by
 by_cases h:p<549
 · exact farGate545r549 p l h
 · exact farGate549r557 p (by omega) r
theorem farGate561r569 (p:ℕ)(l:561≤p)(r:p<569):allFastGate p=true:=by
 by_cases h:p<565
 · exact farGate561r565 p l h
 · exact farGate565r569 p (by omega) r
theorem farGate557r569 (p:ℕ)(l:557≤p)(r:p<569):allFastGate p=true:=by
 by_cases h:p<561
 · exact farGate557r561 p l h
 · exact farGate561r569 p (by omega) r
theorem farGate545r569 (p:ℕ)(l:545≤p)(r:p<569):allFastGate p=true:=by
 by_cases h:p<557
 · exact farGate545r557 p l h
 · exact farGate557r569 p (by omega) r
theorem farGate573r581 (p:ℕ)(l:573≤p)(r:p<581):allFastGate p=true:=by
 by_cases h:p<577
 · exact farGate573r577 p l h
 · exact farGate577r581 p (by omega) r
theorem farGate569r581 (p:ℕ)(l:569≤p)(r:p<581):allFastGate p=true:=by
 by_cases h:p<573
 · exact farGate569r573 p l h
 · exact farGate573r581 p (by omega) r
theorem farGate585r593 (p:ℕ)(l:585≤p)(r:p<593):allFastGate p=true:=by
 by_cases h:p<589
 · exact farGate585r589 p l h
 · exact farGate589r593 p (by omega) r
theorem farGate581r593 (p:ℕ)(l:581≤p)(r:p<593):allFastGate p=true:=by
 by_cases h:p<585
 · exact farGate581r585 p l h
 · exact farGate585r593 p (by omega) r
theorem farGate569r593 (p:ℕ)(l:569≤p)(r:p<593):allFastGate p=true:=by
 by_cases h:p<581
 · exact farGate569r581 p l h
 · exact farGate581r593 p (by omega) r
theorem farGate545r593 (p:ℕ)(l:545≤p)(r:p<593):allFastGate p=true:=by
 by_cases h:p<569
 · exact farGate545r569 p l h
 · exact farGate569r593 p (by omega) r
#print axioms farGate545r593
end A344388.FineRun
