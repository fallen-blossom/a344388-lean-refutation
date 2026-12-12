import FGCutRow7933
import FGCutRow7937
import FGCutRow7941
import FGCutRow7945
import FGCutRow7949
import FGCutRow7953
import FGCutRow7957
import FGCutRow7961
import FGCutRow7965
import FGCutRow7969
import FGCutRow7973
import FGCutRow7977
set_option maxRecDepth 24000
set_option maxHeartbeats 0
namespace A344388.FineRun
open A344388.FinalFine A344388.High A344388.Low A344388.PackedTaylor Real Finset
theorem farGate833r837 (p:ℕ)(l:833≤p)(r:p<837):allFastGate p=true:=FineShared.extract allFastGate 833 4 p fullFlag833 l r
theorem farGate837r841 (p:ℕ)(l:837≤p)(r:p<841):allFastGate p=true:=FineShared.extract allFastGate 837 4 p fullFlag837 l r
theorem farGate841r845 (p:ℕ)(l:841≤p)(r:p<845):allFastGate p=true:=FineShared.extract allFastGate 841 4 p fullFlag841 l r
theorem farGate845r849 (p:ℕ)(l:845≤p)(r:p<849):allFastGate p=true:=FineShared.extract allFastGate 845 4 p fullFlag845 l r
theorem farGate849r853 (p:ℕ)(l:849≤p)(r:p<853):allFastGate p=true:=FineShared.extract allFastGate 849 4 p fullFlag849 l r
theorem farGate853r857 (p:ℕ)(l:853≤p)(r:p<857):allFastGate p=true:=FineShared.extract allFastGate 853 4 p fullFlag853 l r
theorem farGate857r861 (p:ℕ)(l:857≤p)(r:p<861):allFastGate p=true:=FineShared.extract allFastGate 857 4 p fullFlag857 l r
theorem farGate861r865 (p:ℕ)(l:861≤p)(r:p<865):allFastGate p=true:=FineShared.extract allFastGate 861 4 p fullFlag861 l r
theorem farGate865r869 (p:ℕ)(l:865≤p)(r:p<869):allFastGate p=true:=FineShared.extract allFastGate 865 4 p fullFlag865 l r
theorem farGate869r873 (p:ℕ)(l:869≤p)(r:p<873):allFastGate p=true:=FineShared.extract allFastGate 869 4 p fullFlag869 l r
theorem farGate873r877 (p:ℕ)(l:873≤p)(r:p<877):allFastGate p=true:=FineShared.extract allFastGate 873 4 p fullFlag873 l r
theorem farGate877r881 (p:ℕ)(l:877≤p)(r:p<881):allFastGate p=true:=FineShared.extract allFastGate 877 4 p fullFlag877 l r
theorem farGate837r845 (p:ℕ)(l:837≤p)(r:p<845):allFastGate p=true:=by
 by_cases h:p<841
 · exact farGate837r841 p l h
 · exact farGate841r845 p (by omega) r
theorem farGate833r845 (p:ℕ)(l:833≤p)(r:p<845):allFastGate p=true:=by
 by_cases h:p<837
 · exact farGate833r837 p l h
 · exact farGate837r845 p (by omega) r
theorem farGate849r857 (p:ℕ)(l:849≤p)(r:p<857):allFastGate p=true:=by
 by_cases h:p<853
 · exact farGate849r853 p l h
 · exact farGate853r857 p (by omega) r
theorem farGate845r857 (p:ℕ)(l:845≤p)(r:p<857):allFastGate p=true:=by
 by_cases h:p<849
 · exact farGate845r849 p l h
 · exact farGate849r857 p (by omega) r
theorem farGate833r857 (p:ℕ)(l:833≤p)(r:p<857):allFastGate p=true:=by
 by_cases h:p<845
 · exact farGate833r845 p l h
 · exact farGate845r857 p (by omega) r
theorem farGate861r869 (p:ℕ)(l:861≤p)(r:p<869):allFastGate p=true:=by
 by_cases h:p<865
 · exact farGate861r865 p l h
 · exact farGate865r869 p (by omega) r
theorem farGate857r869 (p:ℕ)(l:857≤p)(r:p<869):allFastGate p=true:=by
 by_cases h:p<861
 · exact farGate857r861 p l h
 · exact farGate861r869 p (by omega) r
theorem farGate873r881 (p:ℕ)(l:873≤p)(r:p<881):allFastGate p=true:=by
 by_cases h:p<877
 · exact farGate873r877 p l h
 · exact farGate877r881 p (by omega) r
theorem farGate869r881 (p:ℕ)(l:869≤p)(r:p<881):allFastGate p=true:=by
 by_cases h:p<873
 · exact farGate869r873 p l h
 · exact farGate873r881 p (by omega) r
theorem farGate857r881 (p:ℕ)(l:857≤p)(r:p<881):allFastGate p=true:=by
 by_cases h:p<869
 · exact farGate857r869 p l h
 · exact farGate869r881 p (by omega) r
theorem farGate833r881 (p:ℕ)(l:833≤p)(r:p<881):allFastGate p=true:=by
 by_cases h:p<857
 · exact farGate833r857 p l h
 · exact farGate857r881 p (by omega) r
#print axioms farGate833r881
end A344388.FineRun
