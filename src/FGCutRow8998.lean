import FGCutRow8099
import FGCutRow401
import FGCutRow8100
import FGCutRow8112
import FGCutRow8124
import FGCutRow8136
import FGCutRow8148
import FGCutRow8160
import FGCutRow8172
import FGCutRow8184
import FGCutRow8196
import FGCutRow8208
import FGCutRow8220
set_option maxRecDepth 24000
set_option maxHeartbeats 0
namespace A344388.FineRun
open A344388.Fixed A344388.FinalFine A344388.High A344388.Low A344388.PackedTaylor Real Finset
theorem farGate401r497 (p:ℕ)(l:401≤p)(r:p<497):allFastGate p=true:=by
 by_cases h:p<449
 · exact farGate401r449 p l h
 · exact farGate449r497 p (by omega) r
theorem farGate545r641 (p:ℕ)(l:545≤p)(r:p<641):allFastGate p=true:=by
 by_cases h:p<593
 · exact farGate545r593 p l h
 · exact farGate593r641 p (by omega) r
theorem farGate497r641 (p:ℕ)(l:497≤p)(r:p<641):allFastGate p=true:=by
 by_cases h:p<545
 · exact farGate497r545 p l h
 · exact farGate545r641 p (by omega) r
theorem farGate401r641 (p:ℕ)(l:401≤p)(r:p<641):allFastGate p=true:=by
 by_cases h:p<497
 · exact farGate401r497 p l h
 · exact farGate497r641 p (by omega) r
theorem farGate689r785 (p:ℕ)(l:689≤p)(r:p<785):allFastGate p=true:=by
 by_cases h:p<737
 · exact farGate689r737 p l h
 · exact farGate737r785 p (by omega) r
theorem farGate641r785 (p:ℕ)(l:641≤p)(r:p<785):allFastGate p=true:=by
 by_cases h:p<689
 · exact farGate641r689 p l h
 · exact farGate689r785 p (by omega) r
theorem farGate833r897 (p:ℕ)(l:833≤p)(r:p<897):allFastGate p=true:=by
 by_cases h:p<881
 · exact farGate833r881 p l h
 · exact farGate881r897 p (by omega) r
theorem farGate785r897 (p:ℕ)(l:785≤p)(r:p<897):allFastGate p=true:=by
 by_cases h:p<833
 · exact farGate785r833 p l h
 · exact farGate833r897 p (by omega) r
theorem farGate641r897 (p:ℕ)(l:641≤p)(r:p<897):allFastGate p=true:=by
 by_cases h:p<785
 · exact farGate641r785 p l h
 · exact farGate785r897 p (by omega) r
theorem farGate401r897 (p:ℕ)(l:401≤p)(r:p<897):allFastGate p=true:=by
 by_cases h:p<641
 · exact farGate401r641 p l h
 · exact farGate641r897 p (by omega) r
theorem verifiedFine897 (p:ℕ)(hp:p<897):
 |(∑j∈range 5085,fineW j*realData (param (iFine p)) normG (fineV j))-
 Kreal hr (exp (param (iFine p)))-lbda|≤503/10^11:=by
 by_cases h:p≤400
 · exact verifiedLow401 p h
 · exact wholePoint p hp ((fullIdentity p) ▸ (farGate401r897 p (by omega) hp))
#print axioms verifiedFine897
end A344388.FineRun
