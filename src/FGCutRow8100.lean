import FGCutRow7501
import FGCutRow7505
import FGCutRow7509
import FGCutRow7513
import FGCutRow7517
import FGCutRow7521
import FGCutRow7525
import FGCutRow7529
import FGCutRow7533
import FGCutRow7537
import FGCutRow7541
import FGCutRow7545
set_option maxRecDepth 24000
set_option maxHeartbeats 0
namespace A344388.FineRun
open A344388.FinalFine A344388.High A344388.Low A344388.PackedTaylor Real Finset
theorem farGate401r405 (p:ℕ)(l:401≤p)(r:p<405):allFastGate p=true:=FineShared.extract allFastGate 401 4 p fullFlag401 l r
theorem farGate405r409 (p:ℕ)(l:405≤p)(r:p<409):allFastGate p=true:=FineShared.extract allFastGate 405 4 p fullFlag405 l r
theorem farGate409r413 (p:ℕ)(l:409≤p)(r:p<413):allFastGate p=true:=FineShared.extract allFastGate 409 4 p fullFlag409 l r
theorem farGate413r417 (p:ℕ)(l:413≤p)(r:p<417):allFastGate p=true:=FineShared.extract allFastGate 413 4 p fullFlag413 l r
theorem farGate417r421 (p:ℕ)(l:417≤p)(r:p<421):allFastGate p=true:=FineShared.extract allFastGate 417 4 p fullFlag417 l r
theorem farGate421r425 (p:ℕ)(l:421≤p)(r:p<425):allFastGate p=true:=FineShared.extract allFastGate 421 4 p fullFlag421 l r
theorem farGate425r429 (p:ℕ)(l:425≤p)(r:p<429):allFastGate p=true:=FineShared.extract allFastGate 425 4 p fullFlag425 l r
theorem farGate429r433 (p:ℕ)(l:429≤p)(r:p<433):allFastGate p=true:=FineShared.extract allFastGate 429 4 p fullFlag429 l r
theorem farGate433r437 (p:ℕ)(l:433≤p)(r:p<437):allFastGate p=true:=FineShared.extract allFastGate 433 4 p fullFlag433 l r
theorem farGate437r441 (p:ℕ)(l:437≤p)(r:p<441):allFastGate p=true:=FineShared.extract allFastGate 437 4 p fullFlag437 l r
theorem farGate441r445 (p:ℕ)(l:441≤p)(r:p<445):allFastGate p=true:=FineShared.extract allFastGate 441 4 p fullFlag441 l r
theorem farGate445r449 (p:ℕ)(l:445≤p)(r:p<449):allFastGate p=true:=FineShared.extract allFastGate 445 4 p fullFlag445 l r
theorem farGate405r413 (p:ℕ)(l:405≤p)(r:p<413):allFastGate p=true:=by
 by_cases h:p<409
 · exact farGate405r409 p l h
 · exact farGate409r413 p (by omega) r
theorem farGate401r413 (p:ℕ)(l:401≤p)(r:p<413):allFastGate p=true:=by
 by_cases h:p<405
 · exact farGate401r405 p l h
 · exact farGate405r413 p (by omega) r
theorem farGate417r425 (p:ℕ)(l:417≤p)(r:p<425):allFastGate p=true:=by
 by_cases h:p<421
 · exact farGate417r421 p l h
 · exact farGate421r425 p (by omega) r
theorem farGate413r425 (p:ℕ)(l:413≤p)(r:p<425):allFastGate p=true:=by
 by_cases h:p<417
 · exact farGate413r417 p l h
 · exact farGate417r425 p (by omega) r
theorem farGate401r425 (p:ℕ)(l:401≤p)(r:p<425):allFastGate p=true:=by
 by_cases h:p<413
 · exact farGate401r413 p l h
 · exact farGate413r425 p (by omega) r
theorem farGate429r437 (p:ℕ)(l:429≤p)(r:p<437):allFastGate p=true:=by
 by_cases h:p<433
 · exact farGate429r433 p l h
 · exact farGate433r437 p (by omega) r
theorem farGate425r437 (p:ℕ)(l:425≤p)(r:p<437):allFastGate p=true:=by
 by_cases h:p<429
 · exact farGate425r429 p l h
 · exact farGate429r437 p (by omega) r
theorem farGate441r449 (p:ℕ)(l:441≤p)(r:p<449):allFastGate p=true:=by
 by_cases h:p<445
 · exact farGate441r445 p l h
 · exact farGate445r449 p (by omega) r
theorem farGate437r449 (p:ℕ)(l:437≤p)(r:p<449):allFastGate p=true:=by
 by_cases h:p<441
 · exact farGate437r441 p l h
 · exact farGate441r449 p (by omega) r
theorem farGate425r449 (p:ℕ)(l:425≤p)(r:p<449):allFastGate p=true:=by
 by_cases h:p<437
 · exact farGate425r437 p l h
 · exact farGate437r449 p (by omega) r
theorem farGate401r449 (p:ℕ)(l:401≤p)(r:p<449):allFastGate p=true:=by
 by_cases h:p<425
 · exact farGate401r425 p l h
 · exact farGate425r449 p (by omega) r
#print axioms farGate401r449
end A344388.FineRun
