import FGCutRow7741
import FGCutRow7745
import FGCutRow7749
import FGCutRow7753
import FGCutRow7757
import FGCutRow7761
import FGCutRow7765
import FGCutRow7769
import FGCutRow7773
import FGCutRow7777
import FGCutRow7781
import FGCutRow7785
set_option maxRecDepth 24000
set_option maxHeartbeats 0
namespace A344388.FineRun
open A344388.FinalFine A344388.High A344388.Low A344388.PackedTaylor Real Finset
theorem farGate641r645 (p:ℕ)(l:641≤p)(r:p<645):allFastGate p=true:=FineShared.extract allFastGate 641 4 p fullFlag641 l r
theorem farGate645r649 (p:ℕ)(l:645≤p)(r:p<649):allFastGate p=true:=FineShared.extract allFastGate 645 4 p fullFlag645 l r
theorem farGate649r653 (p:ℕ)(l:649≤p)(r:p<653):allFastGate p=true:=FineShared.extract allFastGate 649 4 p fullFlag649 l r
theorem farGate653r657 (p:ℕ)(l:653≤p)(r:p<657):allFastGate p=true:=FineShared.extract allFastGate 653 4 p fullFlag653 l r
theorem farGate657r661 (p:ℕ)(l:657≤p)(r:p<661):allFastGate p=true:=FineShared.extract allFastGate 657 4 p fullFlag657 l r
theorem farGate661r665 (p:ℕ)(l:661≤p)(r:p<665):allFastGate p=true:=FineShared.extract allFastGate 661 4 p fullFlag661 l r
theorem farGate665r669 (p:ℕ)(l:665≤p)(r:p<669):allFastGate p=true:=FineShared.extract allFastGate 665 4 p fullFlag665 l r
theorem farGate669r673 (p:ℕ)(l:669≤p)(r:p<673):allFastGate p=true:=FineShared.extract allFastGate 669 4 p fullFlag669 l r
theorem farGate673r677 (p:ℕ)(l:673≤p)(r:p<677):allFastGate p=true:=FineShared.extract allFastGate 673 4 p fullFlag673 l r
theorem farGate677r681 (p:ℕ)(l:677≤p)(r:p<681):allFastGate p=true:=FineShared.extract allFastGate 677 4 p fullFlag677 l r
theorem farGate681r685 (p:ℕ)(l:681≤p)(r:p<685):allFastGate p=true:=FineShared.extract allFastGate 681 4 p fullFlag681 l r
theorem farGate685r689 (p:ℕ)(l:685≤p)(r:p<689):allFastGate p=true:=FineShared.extract allFastGate 685 4 p fullFlag685 l r
theorem farGate645r653 (p:ℕ)(l:645≤p)(r:p<653):allFastGate p=true:=by
 by_cases h:p<649
 · exact farGate645r649 p l h
 · exact farGate649r653 p (by omega) r
theorem farGate641r653 (p:ℕ)(l:641≤p)(r:p<653):allFastGate p=true:=by
 by_cases h:p<645
 · exact farGate641r645 p l h
 · exact farGate645r653 p (by omega) r
theorem farGate657r665 (p:ℕ)(l:657≤p)(r:p<665):allFastGate p=true:=by
 by_cases h:p<661
 · exact farGate657r661 p l h
 · exact farGate661r665 p (by omega) r
theorem farGate653r665 (p:ℕ)(l:653≤p)(r:p<665):allFastGate p=true:=by
 by_cases h:p<657
 · exact farGate653r657 p l h
 · exact farGate657r665 p (by omega) r
theorem farGate641r665 (p:ℕ)(l:641≤p)(r:p<665):allFastGate p=true:=by
 by_cases h:p<653
 · exact farGate641r653 p l h
 · exact farGate653r665 p (by omega) r
theorem farGate669r677 (p:ℕ)(l:669≤p)(r:p<677):allFastGate p=true:=by
 by_cases h:p<673
 · exact farGate669r673 p l h
 · exact farGate673r677 p (by omega) r
theorem farGate665r677 (p:ℕ)(l:665≤p)(r:p<677):allFastGate p=true:=by
 by_cases h:p<669
 · exact farGate665r669 p l h
 · exact farGate669r677 p (by omega) r
theorem farGate681r689 (p:ℕ)(l:681≤p)(r:p<689):allFastGate p=true:=by
 by_cases h:p<685
 · exact farGate681r685 p l h
 · exact farGate685r689 p (by omega) r
theorem farGate677r689 (p:ℕ)(l:677≤p)(r:p<689):allFastGate p=true:=by
 by_cases h:p<681
 · exact farGate677r681 p l h
 · exact farGate681r689 p (by omega) r
theorem farGate665r689 (p:ℕ)(l:665≤p)(r:p<689):allFastGate p=true:=by
 by_cases h:p<677
 · exact farGate665r677 p l h
 · exact farGate677r689 p (by omega) r
theorem farGate641r689 (p:ℕ)(l:641≤p)(r:p<689):allFastGate p=true:=by
 by_cases h:p<665
 · exact farGate641r665 p l h
 · exact farGate665r689 p (by omega) r
#print axioms farGate641r689
end A344388.FineRun
