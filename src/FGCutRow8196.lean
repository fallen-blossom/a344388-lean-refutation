import FGCutRow7885
import FGCutRow7889
import FGCutRow7893
import FGCutRow7897
import FGCutRow7901
import FGCutRow7905
import FGCutRow7909
import FGCutRow7913
import FGCutRow7917
import FGCutRow7921
import FGCutRow7925
import FGCutRow7929
set_option maxRecDepth 24000
set_option maxHeartbeats 0
namespace A344388.FineRun
open A344388.FinalFine A344388.High A344388.Low A344388.PackedTaylor Real Finset
theorem farGate785r789 (p:ℕ)(l:785≤p)(r:p<789):allFastGate p=true:=FineShared.extract allFastGate 785 4 p fullFlag785 l r
theorem farGate789r793 (p:ℕ)(l:789≤p)(r:p<793):allFastGate p=true:=FineShared.extract allFastGate 789 4 p fullFlag789 l r
theorem farGate793r797 (p:ℕ)(l:793≤p)(r:p<797):allFastGate p=true:=FineShared.extract allFastGate 793 4 p fullFlag793 l r
theorem farGate797r801 (p:ℕ)(l:797≤p)(r:p<801):allFastGate p=true:=FineShared.extract allFastGate 797 4 p fullFlag797 l r
theorem farGate801r805 (p:ℕ)(l:801≤p)(r:p<805):allFastGate p=true:=FineShared.extract allFastGate 801 4 p fullFlag801 l r
theorem farGate805r809 (p:ℕ)(l:805≤p)(r:p<809):allFastGate p=true:=FineShared.extract allFastGate 805 4 p fullFlag805 l r
theorem farGate809r813 (p:ℕ)(l:809≤p)(r:p<813):allFastGate p=true:=FineShared.extract allFastGate 809 4 p fullFlag809 l r
theorem farGate813r817 (p:ℕ)(l:813≤p)(r:p<817):allFastGate p=true:=FineShared.extract allFastGate 813 4 p fullFlag813 l r
theorem farGate817r821 (p:ℕ)(l:817≤p)(r:p<821):allFastGate p=true:=FineShared.extract allFastGate 817 4 p fullFlag817 l r
theorem farGate821r825 (p:ℕ)(l:821≤p)(r:p<825):allFastGate p=true:=FineShared.extract allFastGate 821 4 p fullFlag821 l r
theorem farGate825r829 (p:ℕ)(l:825≤p)(r:p<829):allFastGate p=true:=FineShared.extract allFastGate 825 4 p fullFlag825 l r
theorem farGate829r833 (p:ℕ)(l:829≤p)(r:p<833):allFastGate p=true:=FineShared.extract allFastGate 829 4 p fullFlag829 l r
theorem farGate789r797 (p:ℕ)(l:789≤p)(r:p<797):allFastGate p=true:=by
 by_cases h:p<793
 · exact farGate789r793 p l h
 · exact farGate793r797 p (by omega) r
theorem farGate785r797 (p:ℕ)(l:785≤p)(r:p<797):allFastGate p=true:=by
 by_cases h:p<789
 · exact farGate785r789 p l h
 · exact farGate789r797 p (by omega) r
theorem farGate801r809 (p:ℕ)(l:801≤p)(r:p<809):allFastGate p=true:=by
 by_cases h:p<805
 · exact farGate801r805 p l h
 · exact farGate805r809 p (by omega) r
theorem farGate797r809 (p:ℕ)(l:797≤p)(r:p<809):allFastGate p=true:=by
 by_cases h:p<801
 · exact farGate797r801 p l h
 · exact farGate801r809 p (by omega) r
theorem farGate785r809 (p:ℕ)(l:785≤p)(r:p<809):allFastGate p=true:=by
 by_cases h:p<797
 · exact farGate785r797 p l h
 · exact farGate797r809 p (by omega) r
theorem farGate813r821 (p:ℕ)(l:813≤p)(r:p<821):allFastGate p=true:=by
 by_cases h:p<817
 · exact farGate813r817 p l h
 · exact farGate817r821 p (by omega) r
theorem farGate809r821 (p:ℕ)(l:809≤p)(r:p<821):allFastGate p=true:=by
 by_cases h:p<813
 · exact farGate809r813 p l h
 · exact farGate813r821 p (by omega) r
theorem farGate825r833 (p:ℕ)(l:825≤p)(r:p<833):allFastGate p=true:=by
 by_cases h:p<829
 · exact farGate825r829 p l h
 · exact farGate829r833 p (by omega) r
theorem farGate821r833 (p:ℕ)(l:821≤p)(r:p<833):allFastGate p=true:=by
 by_cases h:p<825
 · exact farGate821r825 p l h
 · exact farGate825r833 p (by omega) r
theorem farGate809r833 (p:ℕ)(l:809≤p)(r:p<833):allFastGate p=true:=by
 by_cases h:p<821
 · exact farGate809r821 p l h
 · exact farGate821r833 p (by omega) r
theorem farGate785r833 (p:ℕ)(l:785≤p)(r:p<833):allFastGate p=true:=by
 by_cases h:p<809
 · exact farGate785r809 p l h
 · exact farGate809r833 p (by omega) r
#print axioms farGate785r833
end A344388.FineRun
