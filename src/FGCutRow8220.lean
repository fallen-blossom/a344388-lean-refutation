import FGCutRow7981
import FGCutRow7985
import FGCutRow7989
import FGCutRow7993
set_option maxRecDepth 24000
set_option maxHeartbeats 0
namespace A344388.FineRun
open A344388.FinalFine A344388.High A344388.Low A344388.PackedTaylor Real Finset
theorem farGate881r885 (p:ℕ)(l:881≤p)(r:p<885):allFastGate p=true:=FineShared.extract allFastGate 881 4 p fullFlag881 l r
theorem farGate885r889 (p:ℕ)(l:885≤p)(r:p<889):allFastGate p=true:=FineShared.extract allFastGate 885 4 p fullFlag885 l r
theorem farGate889r893 (p:ℕ)(l:889≤p)(r:p<893):allFastGate p=true:=FineShared.extract allFastGate 889 4 p fullFlag889 l r
theorem farGate893r897 (p:ℕ)(l:893≤p)(r:p<897):allFastGate p=true:=FineShared.extract allFastGate 893 4 p fullFlag893 l r
theorem farGate881r889 (p:ℕ)(l:881≤p)(r:p<889):allFastGate p=true:=by
 by_cases h:p<885
 · exact farGate881r885 p l h
 · exact farGate885r889 p (by omega) r
theorem farGate889r897 (p:ℕ)(l:889≤p)(r:p<897):allFastGate p=true:=by
 by_cases h:p<893
 · exact farGate889r893 p l h
 · exact farGate893r897 p (by omega) r
theorem farGate881r897 (p:ℕ)(l:881≤p)(r:p<897):allFastGate p=true:=by
 by_cases h:p<889
 · exact farGate881r889 p l h
 · exact farGate889r897 p (by omega) r
#print axioms farGate881r897
end A344388.FineRun
