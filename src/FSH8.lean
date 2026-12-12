import FSShared
namespace A344388.FineShared
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2600
theorem ckH2400 : flags nH 2400 15=true :=by decide +kernel
theorem ckH2415 : flags nH 2415 15=true :=by decide +kernel
theorem ckH2430 : flags nH 2430 15=true :=by decide +kernel
theorem ckH2445 : flags nH 2445 15=true :=by decide +kernel
theorem ckH2460 : flags nH 2460 15=true :=by decide +kernel
theorem ckH2475 : flags nH 2475 15=true :=by decide +kernel
theorem ckH2490 : flags nH 2490 15=true :=by decide +kernel
theorem ckH2505 : flags nH 2505 15=true :=by decide +kernel
theorem ckH2520 : flags nH 2520 15=true :=by decide +kernel
theorem ckH2535 : flags nH 2535 15=true :=by decide +kernel
theorem ckH2550 : flags nH 2550 15=true :=by decide +kernel
theorem ckH2565 : flags nH 2565 15=true :=by decide +kernel
theorem ckH2580 : flags nH 2580 15=true :=by decide +kernel
theorem ckH2595 : flags nH 2595 15=true :=by decide +kernel
theorem ckH2610 : flags nH 2610 15=true :=by decide +kernel
theorem ckH2625 : flags nH 2625 15=true :=by decide +kernel
theorem ckH2640 : flags nH 2640 15=true :=by decide +kernel
theorem ckH2655 : flags nH 2655 15=true :=by decide +kernel
theorem ckH2670 : flags nH 2670 15=true :=by decide +kernel
theorem ckH2685 : flags nH 2685 15=true :=by decide +kernel
theorem bFSH8 (k:ℕ)(hk:2400≤k)(hk':k<2700):nH k=true:=by
  by_cases b2400:k<2415
  · exact extract _ _ _ k ckH2400 (by omega) (by omega)
  by_cases b2415:k<2430
  · exact extract _ _ _ k ckH2415 (by omega) (by omega)
  by_cases b2430:k<2445
  · exact extract _ _ _ k ckH2430 (by omega) (by omega)
  by_cases b2445:k<2460
  · exact extract _ _ _ k ckH2445 (by omega) (by omega)
  by_cases b2460:k<2475
  · exact extract _ _ _ k ckH2460 (by omega) (by omega)
  by_cases b2475:k<2490
  · exact extract _ _ _ k ckH2475 (by omega) (by omega)
  by_cases b2490:k<2505
  · exact extract _ _ _ k ckH2490 (by omega) (by omega)
  by_cases b2505:k<2520
  · exact extract _ _ _ k ckH2505 (by omega) (by omega)
  by_cases b2520:k<2535
  · exact extract _ _ _ k ckH2520 (by omega) (by omega)
  by_cases b2535:k<2550
  · exact extract _ _ _ k ckH2535 (by omega) (by omega)
  by_cases b2550:k<2565
  · exact extract _ _ _ k ckH2550 (by omega) (by omega)
  by_cases b2565:k<2580
  · exact extract _ _ _ k ckH2565 (by omega) (by omega)
  by_cases b2580:k<2595
  · exact extract _ _ _ k ckH2580 (by omega) (by omega)
  by_cases b2595:k<2610
  · exact extract _ _ _ k ckH2595 (by omega) (by omega)
  by_cases b2610:k<2625
  · exact extract _ _ _ k ckH2610 (by omega) (by omega)
  by_cases b2625:k<2640
  · exact extract _ _ _ k ckH2625 (by omega) (by omega)
  by_cases b2640:k<2655
  · exact extract _ _ _ k ckH2640 (by omega) (by omega)
  by_cases b2655:k<2670
  · exact extract _ _ _ k ckH2655 (by omega) (by omega)
  by_cases b2670:k<2685
  · exact extract _ _ _ k ckH2670 (by omega) (by omega)
  exact extract _ _ _ k ckH2685 (by omega) (by omega)
end A344388.FineShared
