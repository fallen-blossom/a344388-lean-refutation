import FGCutRow7597
import FGCutRow7601
import FGCutRow7605
import FGCutRow7609
import FGCutRow7613
import FGCutRow7617
import FGCutRow7621
import FGCutRow7625
import FGCutRow7629
import FGCutRow7633
import FGCutRow7637
import FGCutRow7641
set_option maxRecDepth 24000
set_option maxHeartbeats 0
namespace A344388.FineRun
open A344388.FinalFine A344388.High A344388.Low A344388.PackedTaylor Real Finset
theorem farGate497r501 (p:ℕ)(l:497≤p)(r:p<501):allFastGate p=true:=FineShared.extract allFastGate 497 4 p fullFlag497 l r
theorem farGate501r505 (p:ℕ)(l:501≤p)(r:p<505):allFastGate p=true:=FineShared.extract allFastGate 501 4 p fullFlag501 l r
theorem farGate505r509 (p:ℕ)(l:505≤p)(r:p<509):allFastGate p=true:=FineShared.extract allFastGate 505 4 p fullFlag505 l r
theorem farGate509r513 (p:ℕ)(l:509≤p)(r:p<513):allFastGate p=true:=FineShared.extract allFastGate 509 4 p fullFlag509 l r
theorem farGate513r517 (p:ℕ)(l:513≤p)(r:p<517):allFastGate p=true:=FineShared.extract allFastGate 513 4 p fullFlag513 l r
theorem farGate517r521 (p:ℕ)(l:517≤p)(r:p<521):allFastGate p=true:=FineShared.extract allFastGate 517 4 p fullFlag517 l r
theorem farGate521r525 (p:ℕ)(l:521≤p)(r:p<525):allFastGate p=true:=FineShared.extract allFastGate 521 4 p fullFlag521 l r
theorem farGate525r529 (p:ℕ)(l:525≤p)(r:p<529):allFastGate p=true:=FineShared.extract allFastGate 525 4 p fullFlag525 l r
theorem farGate529r533 (p:ℕ)(l:529≤p)(r:p<533):allFastGate p=true:=FineShared.extract allFastGate 529 4 p fullFlag529 l r
theorem farGate533r537 (p:ℕ)(l:533≤p)(r:p<537):allFastGate p=true:=FineShared.extract allFastGate 533 4 p fullFlag533 l r
theorem farGate537r541 (p:ℕ)(l:537≤p)(r:p<541):allFastGate p=true:=FineShared.extract allFastGate 537 4 p fullFlag537 l r
theorem farGate541r545 (p:ℕ)(l:541≤p)(r:p<545):allFastGate p=true:=FineShared.extract allFastGate 541 4 p fullFlag541 l r
theorem farGate501r509 (p:ℕ)(l:501≤p)(r:p<509):allFastGate p=true:=by
 by_cases h:p<505
 · exact farGate501r505 p l h
 · exact farGate505r509 p (by omega) r
theorem farGate497r509 (p:ℕ)(l:497≤p)(r:p<509):allFastGate p=true:=by
 by_cases h:p<501
 · exact farGate497r501 p l h
 · exact farGate501r509 p (by omega) r
theorem farGate513r521 (p:ℕ)(l:513≤p)(r:p<521):allFastGate p=true:=by
 by_cases h:p<517
 · exact farGate513r517 p l h
 · exact farGate517r521 p (by omega) r
theorem farGate509r521 (p:ℕ)(l:509≤p)(r:p<521):allFastGate p=true:=by
 by_cases h:p<513
 · exact farGate509r513 p l h
 · exact farGate513r521 p (by omega) r
theorem farGate497r521 (p:ℕ)(l:497≤p)(r:p<521):allFastGate p=true:=by
 by_cases h:p<509
 · exact farGate497r509 p l h
 · exact farGate509r521 p (by omega) r
theorem farGate525r533 (p:ℕ)(l:525≤p)(r:p<533):allFastGate p=true:=by
 by_cases h:p<529
 · exact farGate525r529 p l h
 · exact farGate529r533 p (by omega) r
theorem farGate521r533 (p:ℕ)(l:521≤p)(r:p<533):allFastGate p=true:=by
 by_cases h:p<525
 · exact farGate521r525 p l h
 · exact farGate525r533 p (by omega) r
theorem farGate537r545 (p:ℕ)(l:537≤p)(r:p<545):allFastGate p=true:=by
 by_cases h:p<541
 · exact farGate537r541 p l h
 · exact farGate541r545 p (by omega) r
theorem farGate533r545 (p:ℕ)(l:533≤p)(r:p<545):allFastGate p=true:=by
 by_cases h:p<537
 · exact farGate533r537 p l h
 · exact farGate537r545 p (by omega) r
theorem farGate521r545 (p:ℕ)(l:521≤p)(r:p<545):allFastGate p=true:=by
 by_cases h:p<533
 · exact farGate521r533 p l h
 · exact farGate533r545 p (by omega) r
theorem farGate497r545 (p:ℕ)(l:497≤p)(r:p<545):allFastGate p=true:=by
 by_cases h:p<521
 · exact farGate497r521 p l h
 · exact farGate521r545 p (by omega) r
#print axioms farGate497r545
end A344388.FineRun
