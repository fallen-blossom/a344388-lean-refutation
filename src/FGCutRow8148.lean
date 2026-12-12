import FGCutRow7693
import FGCutRow7697
import FGCutRow7701
import FGCutRow7705
import FGCutRow7709
import FGCutRow7713
import FGCutRow7717
import FGCutRow7721
import FGCutRow7725
import FGCutRow7729
import FGCutRow7733
import FGCutRow7737
set_option maxRecDepth 24000
set_option maxHeartbeats 0
namespace A344388.FineRun
open A344388.FinalFine A344388.High A344388.Low A344388.PackedTaylor Real Finset
theorem farGate593r597 (p:ℕ)(l:593≤p)(r:p<597):allFastGate p=true:=FineShared.extract allFastGate 593 4 p fullFlag593 l r
theorem farGate597r601 (p:ℕ)(l:597≤p)(r:p<601):allFastGate p=true:=FineShared.extract allFastGate 597 4 p fullFlag597 l r
theorem farGate601r605 (p:ℕ)(l:601≤p)(r:p<605):allFastGate p=true:=FineShared.extract allFastGate 601 4 p fullFlag601 l r
theorem farGate605r609 (p:ℕ)(l:605≤p)(r:p<609):allFastGate p=true:=FineShared.extract allFastGate 605 4 p fullFlag605 l r
theorem farGate609r613 (p:ℕ)(l:609≤p)(r:p<613):allFastGate p=true:=FineShared.extract allFastGate 609 4 p fullFlag609 l r
theorem farGate613r617 (p:ℕ)(l:613≤p)(r:p<617):allFastGate p=true:=FineShared.extract allFastGate 613 4 p fullFlag613 l r
theorem farGate617r621 (p:ℕ)(l:617≤p)(r:p<621):allFastGate p=true:=FineShared.extract allFastGate 617 4 p fullFlag617 l r
theorem farGate621r625 (p:ℕ)(l:621≤p)(r:p<625):allFastGate p=true:=FineShared.extract allFastGate 621 4 p fullFlag621 l r
theorem farGate625r629 (p:ℕ)(l:625≤p)(r:p<629):allFastGate p=true:=FineShared.extract allFastGate 625 4 p fullFlag625 l r
theorem farGate629r633 (p:ℕ)(l:629≤p)(r:p<633):allFastGate p=true:=FineShared.extract allFastGate 629 4 p fullFlag629 l r
theorem farGate633r637 (p:ℕ)(l:633≤p)(r:p<637):allFastGate p=true:=FineShared.extract allFastGate 633 4 p fullFlag633 l r
theorem farGate637r641 (p:ℕ)(l:637≤p)(r:p<641):allFastGate p=true:=FineShared.extract allFastGate 637 4 p fullFlag637 l r
theorem farGate597r605 (p:ℕ)(l:597≤p)(r:p<605):allFastGate p=true:=by
 by_cases h:p<601
 · exact farGate597r601 p l h
 · exact farGate601r605 p (by omega) r
theorem farGate593r605 (p:ℕ)(l:593≤p)(r:p<605):allFastGate p=true:=by
 by_cases h:p<597
 · exact farGate593r597 p l h
 · exact farGate597r605 p (by omega) r
theorem farGate609r617 (p:ℕ)(l:609≤p)(r:p<617):allFastGate p=true:=by
 by_cases h:p<613
 · exact farGate609r613 p l h
 · exact farGate613r617 p (by omega) r
theorem farGate605r617 (p:ℕ)(l:605≤p)(r:p<617):allFastGate p=true:=by
 by_cases h:p<609
 · exact farGate605r609 p l h
 · exact farGate609r617 p (by omega) r
theorem farGate593r617 (p:ℕ)(l:593≤p)(r:p<617):allFastGate p=true:=by
 by_cases h:p<605
 · exact farGate593r605 p l h
 · exact farGate605r617 p (by omega) r
theorem farGate621r629 (p:ℕ)(l:621≤p)(r:p<629):allFastGate p=true:=by
 by_cases h:p<625
 · exact farGate621r625 p l h
 · exact farGate625r629 p (by omega) r
theorem farGate617r629 (p:ℕ)(l:617≤p)(r:p<629):allFastGate p=true:=by
 by_cases h:p<621
 · exact farGate617r621 p l h
 · exact farGate621r629 p (by omega) r
theorem farGate633r641 (p:ℕ)(l:633≤p)(r:p<641):allFastGate p=true:=by
 by_cases h:p<637
 · exact farGate633r637 p l h
 · exact farGate637r641 p (by omega) r
theorem farGate629r641 (p:ℕ)(l:629≤p)(r:p<641):allFastGate p=true:=by
 by_cases h:p<633
 · exact farGate629r633 p l h
 · exact farGate633r641 p (by omega) r
theorem farGate617r641 (p:ℕ)(l:617≤p)(r:p<641):allFastGate p=true:=by
 by_cases h:p<629
 · exact farGate617r629 p l h
 · exact farGate629r641 p (by omega) r
theorem farGate593r641 (p:ℕ)(l:593≤p)(r:p<641):allFastGate p=true:=by
 by_cases h:p<617
 · exact farGate593r617 p l h
 · exact farGate617r641 p (by omega) r
#print axioms farGate593r641
end A344388.FineRun
