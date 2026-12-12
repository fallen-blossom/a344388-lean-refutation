import FGCutRow7789
import FGCutRow7793
import FGCutRow7797
import FGCutRow7801
import FGCutRow7805
import FGCutRow7809
import FGCutRow7813
import FGCutRow7817
import FGCutRow7821
import FGCutRow7825
import FGCutRow7829
import FGCutRow7833
set_option maxRecDepth 24000
set_option maxHeartbeats 0
namespace A344388.FineRun
open A344388.FinalFine A344388.High A344388.Low A344388.PackedTaylor Real Finset
theorem farGate689r693 (p:ℕ)(l:689≤p)(r:p<693):allFastGate p=true:=FineShared.extract allFastGate 689 4 p fullFlag689 l r
theorem farGate693r697 (p:ℕ)(l:693≤p)(r:p<697):allFastGate p=true:=FineShared.extract allFastGate 693 4 p fullFlag693 l r
theorem farGate697r701 (p:ℕ)(l:697≤p)(r:p<701):allFastGate p=true:=FineShared.extract allFastGate 697 4 p fullFlag697 l r
theorem farGate701r705 (p:ℕ)(l:701≤p)(r:p<705):allFastGate p=true:=FineShared.extract allFastGate 701 4 p fullFlag701 l r
theorem farGate705r709 (p:ℕ)(l:705≤p)(r:p<709):allFastGate p=true:=FineShared.extract allFastGate 705 4 p fullFlag705 l r
theorem farGate709r713 (p:ℕ)(l:709≤p)(r:p<713):allFastGate p=true:=FineShared.extract allFastGate 709 4 p fullFlag709 l r
theorem farGate713r717 (p:ℕ)(l:713≤p)(r:p<717):allFastGate p=true:=FineShared.extract allFastGate 713 4 p fullFlag713 l r
theorem farGate717r721 (p:ℕ)(l:717≤p)(r:p<721):allFastGate p=true:=FineShared.extract allFastGate 717 4 p fullFlag717 l r
theorem farGate721r725 (p:ℕ)(l:721≤p)(r:p<725):allFastGate p=true:=FineShared.extract allFastGate 721 4 p fullFlag721 l r
theorem farGate725r729 (p:ℕ)(l:725≤p)(r:p<729):allFastGate p=true:=FineShared.extract allFastGate 725 4 p fullFlag725 l r
theorem farGate729r733 (p:ℕ)(l:729≤p)(r:p<733):allFastGate p=true:=FineShared.extract allFastGate 729 4 p fullFlag729 l r
theorem farGate733r737 (p:ℕ)(l:733≤p)(r:p<737):allFastGate p=true:=FineShared.extract allFastGate 733 4 p fullFlag733 l r
theorem farGate693r701 (p:ℕ)(l:693≤p)(r:p<701):allFastGate p=true:=by
 by_cases h:p<697
 · exact farGate693r697 p l h
 · exact farGate697r701 p (by omega) r
theorem farGate689r701 (p:ℕ)(l:689≤p)(r:p<701):allFastGate p=true:=by
 by_cases h:p<693
 · exact farGate689r693 p l h
 · exact farGate693r701 p (by omega) r
theorem farGate705r713 (p:ℕ)(l:705≤p)(r:p<713):allFastGate p=true:=by
 by_cases h:p<709
 · exact farGate705r709 p l h
 · exact farGate709r713 p (by omega) r
theorem farGate701r713 (p:ℕ)(l:701≤p)(r:p<713):allFastGate p=true:=by
 by_cases h:p<705
 · exact farGate701r705 p l h
 · exact farGate705r713 p (by omega) r
theorem farGate689r713 (p:ℕ)(l:689≤p)(r:p<713):allFastGate p=true:=by
 by_cases h:p<701
 · exact farGate689r701 p l h
 · exact farGate701r713 p (by omega) r
theorem farGate717r725 (p:ℕ)(l:717≤p)(r:p<725):allFastGate p=true:=by
 by_cases h:p<721
 · exact farGate717r721 p l h
 · exact farGate721r725 p (by omega) r
theorem farGate713r725 (p:ℕ)(l:713≤p)(r:p<725):allFastGate p=true:=by
 by_cases h:p<717
 · exact farGate713r717 p l h
 · exact farGate717r725 p (by omega) r
theorem farGate729r737 (p:ℕ)(l:729≤p)(r:p<737):allFastGate p=true:=by
 by_cases h:p<733
 · exact farGate729r733 p l h
 · exact farGate733r737 p (by omega) r
theorem farGate725r737 (p:ℕ)(l:725≤p)(r:p<737):allFastGate p=true:=by
 by_cases h:p<729
 · exact farGate725r729 p l h
 · exact farGate729r737 p (by omega) r
theorem farGate713r737 (p:ℕ)(l:713≤p)(r:p<737):allFastGate p=true:=by
 by_cases h:p<725
 · exact farGate713r725 p l h
 · exact farGate725r737 p (by omega) r
theorem farGate689r737 (p:ℕ)(l:689≤p)(r:p<737):allFastGate p=true:=by
 by_cases h:p<713
 · exact farGate689r713 p l h
 · exact farGate713r737 p (by omega) r
#print axioms farGate689r737
end A344388.FineRun
