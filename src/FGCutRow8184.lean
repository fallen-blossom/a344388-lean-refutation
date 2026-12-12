import FGCutRow7837
import FGCutRow7841
import FGCutRow7845
import FGCutRow7849
import FGCutRow7853
import FGCutRow7857
import FGCutRow7861
import FGCutRow7865
import FGCutRow7869
import FGCutRow7873
import FGCutRow7877
import FGCutRow7881
set_option maxRecDepth 24000
set_option maxHeartbeats 0
namespace A344388.FineRun
open A344388.FinalFine A344388.High A344388.Low A344388.PackedTaylor Real Finset
theorem farGate737r741 (p:ℕ)(l:737≤p)(r:p<741):allFastGate p=true:=FineShared.extract allFastGate 737 4 p fullFlag737 l r
theorem farGate741r745 (p:ℕ)(l:741≤p)(r:p<745):allFastGate p=true:=FineShared.extract allFastGate 741 4 p fullFlag741 l r
theorem farGate745r749 (p:ℕ)(l:745≤p)(r:p<749):allFastGate p=true:=FineShared.extract allFastGate 745 4 p fullFlag745 l r
theorem farGate749r753 (p:ℕ)(l:749≤p)(r:p<753):allFastGate p=true:=FineShared.extract allFastGate 749 4 p fullFlag749 l r
theorem farGate753r757 (p:ℕ)(l:753≤p)(r:p<757):allFastGate p=true:=FineShared.extract allFastGate 753 4 p fullFlag753 l r
theorem farGate757r761 (p:ℕ)(l:757≤p)(r:p<761):allFastGate p=true:=FineShared.extract allFastGate 757 4 p fullFlag757 l r
theorem farGate761r765 (p:ℕ)(l:761≤p)(r:p<765):allFastGate p=true:=FineShared.extract allFastGate 761 4 p fullFlag761 l r
theorem farGate765r769 (p:ℕ)(l:765≤p)(r:p<769):allFastGate p=true:=FineShared.extract allFastGate 765 4 p fullFlag765 l r
theorem farGate769r773 (p:ℕ)(l:769≤p)(r:p<773):allFastGate p=true:=FineShared.extract allFastGate 769 4 p fullFlag769 l r
theorem farGate773r777 (p:ℕ)(l:773≤p)(r:p<777):allFastGate p=true:=FineShared.extract allFastGate 773 4 p fullFlag773 l r
theorem farGate777r781 (p:ℕ)(l:777≤p)(r:p<781):allFastGate p=true:=FineShared.extract allFastGate 777 4 p fullFlag777 l r
theorem farGate781r785 (p:ℕ)(l:781≤p)(r:p<785):allFastGate p=true:=FineShared.extract allFastGate 781 4 p fullFlag781 l r
theorem farGate741r749 (p:ℕ)(l:741≤p)(r:p<749):allFastGate p=true:=by
 by_cases h:p<745
 · exact farGate741r745 p l h
 · exact farGate745r749 p (by omega) r
theorem farGate737r749 (p:ℕ)(l:737≤p)(r:p<749):allFastGate p=true:=by
 by_cases h:p<741
 · exact farGate737r741 p l h
 · exact farGate741r749 p (by omega) r
theorem farGate753r761 (p:ℕ)(l:753≤p)(r:p<761):allFastGate p=true:=by
 by_cases h:p<757
 · exact farGate753r757 p l h
 · exact farGate757r761 p (by omega) r
theorem farGate749r761 (p:ℕ)(l:749≤p)(r:p<761):allFastGate p=true:=by
 by_cases h:p<753
 · exact farGate749r753 p l h
 · exact farGate753r761 p (by omega) r
theorem farGate737r761 (p:ℕ)(l:737≤p)(r:p<761):allFastGate p=true:=by
 by_cases h:p<749
 · exact farGate737r749 p l h
 · exact farGate749r761 p (by omega) r
theorem farGate765r773 (p:ℕ)(l:765≤p)(r:p<773):allFastGate p=true:=by
 by_cases h:p<769
 · exact farGate765r769 p l h
 · exact farGate769r773 p (by omega) r
theorem farGate761r773 (p:ℕ)(l:761≤p)(r:p<773):allFastGate p=true:=by
 by_cases h:p<765
 · exact farGate761r765 p l h
 · exact farGate765r773 p (by omega) r
theorem farGate777r785 (p:ℕ)(l:777≤p)(r:p<785):allFastGate p=true:=by
 by_cases h:p<781
 · exact farGate777r781 p l h
 · exact farGate781r785 p (by omega) r
theorem farGate773r785 (p:ℕ)(l:773≤p)(r:p<785):allFastGate p=true:=by
 by_cases h:p<777
 · exact farGate773r777 p l h
 · exact farGate777r785 p (by omega) r
theorem farGate761r785 (p:ℕ)(l:761≤p)(r:p<785):allFastGate p=true:=by
 by_cases h:p<773
 · exact farGate761r773 p l h
 · exact farGate773r785 p (by omega) r
theorem farGate737r785 (p:ℕ)(l:737≤p)(r:p<785):allFastGate p=true:=by
 by_cases h:p<761
 · exact farGate737r761 p l h
 · exact farGate761r785 p (by omega) r
#print axioms farGate737r785
end A344388.FineRun
