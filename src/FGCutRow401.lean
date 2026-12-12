import FGCutRow400
import FGCutRow2300
import FGCutRow2310
import FGCutRow2320
import FGCutRow2330
import FGCutRow2340
import FGCutRow2350
import FGCutRow2360
import FGCutRow2370
import FGCutRow2380
import FGCutRow2390
import FGCutRow2400
import FGCutRow2410
import FGCutRow2420
import FGCutRow2430
import FGCutRow2440
import FGCutRow2450
import FGCutRow2460
import FGCutRow2470
import FGCutRow2480
import FGCutRow2490
import FGCutRow2500
import FGCutRow2510
import FGCutRow2520
import FGCutRow2530
import FGCutRow2540
import FGCutRow2550
import FGCutRow2560
import FGCutRow2570
import FGCutRow2580
import FGCutRow2590
import FGCutRow2600
import FGCutRow2610
import FGCutRow2620
import FGCutRow2630
import FGCutRow2640
import FGCutRow2650
import FGCutRow2660
import FGCutRow2670
import FGCutRow2680
import FGCutRow2690
import FGCutRow2700
set_option maxRecDepth 16000
namespace A344388.FineRun
open A344388.Fixed A344388.FinalFine A344388.High A344388.Low A344388.PackedTaylor Real Finset
theorem fgate0e10 (p:ℕ)(l:0≤p)(r:p<10):fastGate p=true:=FineShared.extract fastGate 0 10 p tFlag0 l r
theorem fgate10e20 (p:ℕ)(l:10≤p)(r:p<20):fastGate p=true:=FineShared.extract fastGate 10 10 p tFlag10 l r
theorem fgate0e20 (p:ℕ)(l:0≤p)(r:p<20):fastGate p=true:=by
 by_cases h:p<10
 · exact fgate0e10 p l h
 · exact fgate10e20 p (by omega) r
theorem fgate20e30 (p:ℕ)(l:20≤p)(r:p<30):fastGate p=true:=FineShared.extract fastGate 20 10 p tFlag20 l r
theorem fgate30e40 (p:ℕ)(l:30≤p)(r:p<40):fastGate p=true:=FineShared.extract fastGate 30 10 p tFlag30 l r
theorem fgate40e50 (p:ℕ)(l:40≤p)(r:p<50):fastGate p=true:=FineShared.extract fastGate 40 10 p tFlag40 l r
theorem fgate30e50 (p:ℕ)(l:30≤p)(r:p<50):fastGate p=true:=by
 by_cases h:p<40
 · exact fgate30e40 p l h
 · exact fgate40e50 p (by omega) r
theorem fgate20e50 (p:ℕ)(l:20≤p)(r:p<50):fastGate p=true:=by
 by_cases h:p<30
 · exact fgate20e30 p l h
 · exact fgate30e50 p (by omega) r
theorem fgate0e50 (p:ℕ)(l:0≤p)(r:p<50):fastGate p=true:=by
 by_cases h:p<20
 · exact fgate0e20 p l h
 · exact fgate20e50 p (by omega) r
theorem fgate50e60 (p:ℕ)(l:50≤p)(r:p<60):fastGate p=true:=FineShared.extract fastGate 50 10 p tFlag50 l r
theorem fgate60e70 (p:ℕ)(l:60≤p)(r:p<70):fastGate p=true:=FineShared.extract fastGate 60 10 p tFlag60 l r
theorem fgate50e70 (p:ℕ)(l:50≤p)(r:p<70):fastGate p=true:=by
 by_cases h:p<60
 · exact fgate50e60 p l h
 · exact fgate60e70 p (by omega) r
theorem fgate70e80 (p:ℕ)(l:70≤p)(r:p<80):fastGate p=true:=FineShared.extract fastGate 70 10 p tFlag70 l r
theorem fgate80e90 (p:ℕ)(l:80≤p)(r:p<90):fastGate p=true:=FineShared.extract fastGate 80 10 p tFlag80 l r
theorem fgate90e100 (p:ℕ)(l:90≤p)(r:p<100):fastGate p=true:=FineShared.extract fastGate 90 10 p tFlag90 l r
theorem fgate80e100 (p:ℕ)(l:80≤p)(r:p<100):fastGate p=true:=by
 by_cases h:p<90
 · exact fgate80e90 p l h
 · exact fgate90e100 p (by omega) r
theorem fgate70e100 (p:ℕ)(l:70≤p)(r:p<100):fastGate p=true:=by
 by_cases h:p<80
 · exact fgate70e80 p l h
 · exact fgate80e100 p (by omega) r
theorem fgate50e100 (p:ℕ)(l:50≤p)(r:p<100):fastGate p=true:=by
 by_cases h:p<70
 · exact fgate50e70 p l h
 · exact fgate70e100 p (by omega) r
theorem fgate0e100 (p:ℕ)(l:0≤p)(r:p<100):fastGate p=true:=by
 by_cases h:p<50
 · exact fgate0e50 p l h
 · exact fgate50e100 p (by omega) r
theorem fgate100e110 (p:ℕ)(l:100≤p)(r:p<110):fastGate p=true:=FineShared.extract fastGate 100 10 p tFlag100 l r
theorem fgate110e120 (p:ℕ)(l:110≤p)(r:p<120):fastGate p=true:=FineShared.extract fastGate 110 10 p tFlag110 l r
theorem fgate100e120 (p:ℕ)(l:100≤p)(r:p<120):fastGate p=true:=by
 by_cases h:p<110
 · exact fgate100e110 p l h
 · exact fgate110e120 p (by omega) r
theorem fgate120e130 (p:ℕ)(l:120≤p)(r:p<130):fastGate p=true:=FineShared.extract fastGate 120 10 p tFlag120 l r
theorem fgate130e140 (p:ℕ)(l:130≤p)(r:p<140):fastGate p=true:=FineShared.extract fastGate 130 10 p tFlag130 l r
theorem fgate140e150 (p:ℕ)(l:140≤p)(r:p<150):fastGate p=true:=FineShared.extract fastGate 140 10 p tFlag140 l r
theorem fgate130e150 (p:ℕ)(l:130≤p)(r:p<150):fastGate p=true:=by
 by_cases h:p<140
 · exact fgate130e140 p l h
 · exact fgate140e150 p (by omega) r
theorem fgate120e150 (p:ℕ)(l:120≤p)(r:p<150):fastGate p=true:=by
 by_cases h:p<130
 · exact fgate120e130 p l h
 · exact fgate130e150 p (by omega) r
theorem fgate100e150 (p:ℕ)(l:100≤p)(r:p<150):fastGate p=true:=by
 by_cases h:p<120
 · exact fgate100e120 p l h
 · exact fgate120e150 p (by omega) r
theorem fgate150e160 (p:ℕ)(l:150≤p)(r:p<160):fastGate p=true:=FineShared.extract fastGate 150 10 p tFlag150 l r
theorem fgate160e170 (p:ℕ)(l:160≤p)(r:p<170):fastGate p=true:=FineShared.extract fastGate 160 10 p tFlag160 l r
theorem fgate150e170 (p:ℕ)(l:150≤p)(r:p<170):fastGate p=true:=by
 by_cases h:p<160
 · exact fgate150e160 p l h
 · exact fgate160e170 p (by omega) r
theorem fgate170e180 (p:ℕ)(l:170≤p)(r:p<180):fastGate p=true:=FineShared.extract fastGate 170 10 p tFlag170 l r
theorem fgate180e190 (p:ℕ)(l:180≤p)(r:p<190):fastGate p=true:=FineShared.extract fastGate 180 10 p tFlag180 l r
theorem fgate190e200 (p:ℕ)(l:190≤p)(r:p<200):fastGate p=true:=FineShared.extract fastGate 190 10 p tFlag190 l r
theorem fgate180e200 (p:ℕ)(l:180≤p)(r:p<200):fastGate p=true:=by
 by_cases h:p<190
 · exact fgate180e190 p l h
 · exact fgate190e200 p (by omega) r
theorem fgate170e200 (p:ℕ)(l:170≤p)(r:p<200):fastGate p=true:=by
 by_cases h:p<180
 · exact fgate170e180 p l h
 · exact fgate180e200 p (by omega) r
theorem fgate150e200 (p:ℕ)(l:150≤p)(r:p<200):fastGate p=true:=by
 by_cases h:p<170
 · exact fgate150e170 p l h
 · exact fgate170e200 p (by omega) r
theorem fgate100e200 (p:ℕ)(l:100≤p)(r:p<200):fastGate p=true:=by
 by_cases h:p<150
 · exact fgate100e150 p l h
 · exact fgate150e200 p (by omega) r
theorem fgate0e200 (p:ℕ)(l:0≤p)(r:p<200):fastGate p=true:=by
 by_cases h:p<100
 · exact fgate0e100 p l h
 · exact fgate100e200 p (by omega) r
theorem fgate200e210 (p:ℕ)(l:200≤p)(r:p<210):fastGate p=true:=FineShared.extract fastGate 200 10 p tFlag200 l r
theorem fgate210e220 (p:ℕ)(l:210≤p)(r:p<220):fastGate p=true:=FineShared.extract fastGate 210 10 p tFlag210 l r
theorem fgate200e220 (p:ℕ)(l:200≤p)(r:p<220):fastGate p=true:=by
 by_cases h:p<210
 · exact fgate200e210 p l h
 · exact fgate210e220 p (by omega) r
theorem fgate220e230 (p:ℕ)(l:220≤p)(r:p<230):fastGate p=true:=FineShared.extract fastGate 220 10 p tFlag220 l r
theorem fgate230e240 (p:ℕ)(l:230≤p)(r:p<240):fastGate p=true:=FineShared.extract fastGate 230 10 p tFlag230 l r
theorem fgate240e250 (p:ℕ)(l:240≤p)(r:p<250):fastGate p=true:=FineShared.extract fastGate 240 10 p tFlag240 l r
theorem fgate230e250 (p:ℕ)(l:230≤p)(r:p<250):fastGate p=true:=by
 by_cases h:p<240
 · exact fgate230e240 p l h
 · exact fgate240e250 p (by omega) r
theorem fgate220e250 (p:ℕ)(l:220≤p)(r:p<250):fastGate p=true:=by
 by_cases h:p<230
 · exact fgate220e230 p l h
 · exact fgate230e250 p (by omega) r
theorem fgate200e250 (p:ℕ)(l:200≤p)(r:p<250):fastGate p=true:=by
 by_cases h:p<220
 · exact fgate200e220 p l h
 · exact fgate220e250 p (by omega) r
theorem fgate250e260 (p:ℕ)(l:250≤p)(r:p<260):fastGate p=true:=FineShared.extract fastGate 250 10 p tFlag250 l r
theorem fgate260e270 (p:ℕ)(l:260≤p)(r:p<270):fastGate p=true:=FineShared.extract fastGate 260 10 p tFlag260 l r
theorem fgate250e270 (p:ℕ)(l:250≤p)(r:p<270):fastGate p=true:=by
 by_cases h:p<260
 · exact fgate250e260 p l h
 · exact fgate260e270 p (by omega) r
theorem fgate270e280 (p:ℕ)(l:270≤p)(r:p<280):fastGate p=true:=FineShared.extract fastGate 270 10 p tFlag270 l r
theorem fgate280e290 (p:ℕ)(l:280≤p)(r:p<290):fastGate p=true:=FineShared.extract fastGate 280 10 p tFlag280 l r
theorem fgate290e300 (p:ℕ)(l:290≤p)(r:p<300):fastGate p=true:=FineShared.extract fastGate 290 10 p tFlag290 l r
theorem fgate280e300 (p:ℕ)(l:280≤p)(r:p<300):fastGate p=true:=by
 by_cases h:p<290
 · exact fgate280e290 p l h
 · exact fgate290e300 p (by omega) r
theorem fgate270e300 (p:ℕ)(l:270≤p)(r:p<300):fastGate p=true:=by
 by_cases h:p<280
 · exact fgate270e280 p l h
 · exact fgate280e300 p (by omega) r
theorem fgate250e300 (p:ℕ)(l:250≤p)(r:p<300):fastGate p=true:=by
 by_cases h:p<270
 · exact fgate250e270 p l h
 · exact fgate270e300 p (by omega) r
theorem fgate200e300 (p:ℕ)(l:200≤p)(r:p<300):fastGate p=true:=by
 by_cases h:p<250
 · exact fgate200e250 p l h
 · exact fgate250e300 p (by omega) r
theorem fgate300e310 (p:ℕ)(l:300≤p)(r:p<310):fastGate p=true:=FineShared.extract fastGate 300 10 p tFlag300 l r
theorem fgate310e320 (p:ℕ)(l:310≤p)(r:p<320):fastGate p=true:=FineShared.extract fastGate 310 10 p tFlag310 l r
theorem fgate300e320 (p:ℕ)(l:300≤p)(r:p<320):fastGate p=true:=by
 by_cases h:p<310
 · exact fgate300e310 p l h
 · exact fgate310e320 p (by omega) r
theorem fgate320e330 (p:ℕ)(l:320≤p)(r:p<330):fastGate p=true:=FineShared.extract fastGate 320 10 p tFlag320 l r
theorem fgate330e340 (p:ℕ)(l:330≤p)(r:p<340):fastGate p=true:=FineShared.extract fastGate 330 10 p tFlag330 l r
theorem fgate340e350 (p:ℕ)(l:340≤p)(r:p<350):fastGate p=true:=FineShared.extract fastGate 340 10 p tFlag340 l r
theorem fgate330e350 (p:ℕ)(l:330≤p)(r:p<350):fastGate p=true:=by
 by_cases h:p<340
 · exact fgate330e340 p l h
 · exact fgate340e350 p (by omega) r
theorem fgate320e350 (p:ℕ)(l:320≤p)(r:p<350):fastGate p=true:=by
 by_cases h:p<330
 · exact fgate320e330 p l h
 · exact fgate330e350 p (by omega) r
theorem fgate300e350 (p:ℕ)(l:300≤p)(r:p<350):fastGate p=true:=by
 by_cases h:p<320
 · exact fgate300e320 p l h
 · exact fgate320e350 p (by omega) r
theorem fgate350e360 (p:ℕ)(l:350≤p)(r:p<360):fastGate p=true:=FineShared.extract fastGate 350 10 p tFlag350 l r
theorem fgate360e370 (p:ℕ)(l:360≤p)(r:p<370):fastGate p=true:=FineShared.extract fastGate 360 10 p tFlag360 l r
theorem fgate370e380 (p:ℕ)(l:370≤p)(r:p<380):fastGate p=true:=FineShared.extract fastGate 370 10 p tFlag370 l r
theorem fgate360e380 (p:ℕ)(l:360≤p)(r:p<380):fastGate p=true:=by
 by_cases h:p<370
 · exact fgate360e370 p l h
 · exact fgate370e380 p (by omega) r
theorem fgate350e380 (p:ℕ)(l:350≤p)(r:p<380):fastGate p=true:=by
 by_cases h:p<360
 · exact fgate350e360 p l h
 · exact fgate360e380 p (by omega) r
theorem fgate380e390 (p:ℕ)(l:380≤p)(r:p<390):fastGate p=true:=FineShared.extract fastGate 380 10 p tFlag380 l r
theorem fgate390e400 (p:ℕ)(l:390≤p)(r:p<400):fastGate p=true:=FineShared.extract fastGate 390 10 p tFlag390 l r
theorem fgate400e401 (p:ℕ)(l:400≤p)(r:p<401):fastGate p=true:=FineShared.extract fastGate 400 1 p tFlag400 l r
theorem fgate390e401 (p:ℕ)(l:390≤p)(r:p<401):fastGate p=true:=by
 by_cases h:p<400
 · exact fgate390e400 p l h
 · exact fgate400e401 p (by omega) r
theorem fgate380e401 (p:ℕ)(l:380≤p)(r:p<401):fastGate p=true:=by
 by_cases h:p<390
 · exact fgate380e390 p l h
 · exact fgate390e401 p (by omega) r
theorem fgate350e401 (p:ℕ)(l:350≤p)(r:p<401):fastGate p=true:=by
 by_cases h:p<380
 · exact fgate350e380 p l h
 · exact fgate380e401 p (by omega) r
theorem fgate300e401 (p:ℕ)(l:300≤p)(r:p<401):fastGate p=true:=by
 by_cases h:p<350
 · exact fgate300e350 p l h
 · exact fgate350e401 p (by omega) r
theorem fgate200e401 (p:ℕ)(l:200≤p)(r:p<401):fastGate p=true:=by
 by_cases h:p<300
 · exact fgate200e300 p l h
 · exact fgate300e401 p (by omega) r
theorem fgate0e401 (p:ℕ)(l:0≤p)(r:p<401):fastGate p=true:=by
 by_cases h:p<200
 · exact fgate0e200 p l h
 · exact fgate200e401 p (by omega) r
theorem verifiedLow401 (p:ℕ)(hp:p≤400):
 |(∑j∈range 5085,fineW j*realData (param (iFine p)) normG (fineV j))-
 Kreal hr (exp (param (iFine p)))-lbda|≤503/10^11:=
 firstPoint p hp (fastToTrial p hp (fgate0e401 p (Nat.zero_le _) (by omega)))
#print axioms verifiedLow401
end A344388.FineRun
