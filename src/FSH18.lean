import FSShared
namespace A344388.FineShared
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2600
theorem ckH5400 : flags nH 5400 15=true :=by decide +kernel
theorem ckH5415 : flags nH 5415 15=true :=by decide +kernel
theorem ckH5430 : flags nH 5430 15=true :=by decide +kernel
theorem ckH5445 : flags nH 5445 15=true :=by decide +kernel
theorem ckH5460 : flags nH 5460 15=true :=by decide +kernel
theorem ckH5475 : flags nH 5475 15=true :=by decide +kernel
theorem ckH5490 : flags nH 5490 15=true :=by decide +kernel
theorem ckH5505 : flags nH 5505 15=true :=by decide +kernel
theorem ckH5520 : flags nH 5520 15=true :=by decide +kernel
theorem ckH5535 : flags nH 5535 15=true :=by decide +kernel
theorem ckH5550 : flags nH 5550 15=true :=by decide +kernel
theorem ckH5565 : flags nH 5565 15=true :=by decide +kernel
theorem ckH5580 : flags nH 5580 15=true :=by decide +kernel
theorem ckH5595 : flags nH 5595 15=true :=by decide +kernel
theorem ckH5610 : flags nH 5610 15=true :=by decide +kernel
theorem ckH5625 : flags nH 5625 15=true :=by decide +kernel
theorem ckH5640 : flags nH 5640 15=true :=by decide +kernel
theorem ckH5655 : flags nH 5655 15=true :=by decide +kernel
theorem ckH5670 : flags nH 5670 15=true :=by decide +kernel
theorem ckH5685 : flags nH 5685 15=true :=by decide +kernel
theorem bFSH18 (k:ℕ)(hk:5400≤k)(hk':k<5700):nH k=true:=by
  by_cases b5400:k<5415
  · exact extract _ _ _ k ckH5400 (by omega) (by omega)
  by_cases b5415:k<5430
  · exact extract _ _ _ k ckH5415 (by omega) (by omega)
  by_cases b5430:k<5445
  · exact extract _ _ _ k ckH5430 (by omega) (by omega)
  by_cases b5445:k<5460
  · exact extract _ _ _ k ckH5445 (by omega) (by omega)
  by_cases b5460:k<5475
  · exact extract _ _ _ k ckH5460 (by omega) (by omega)
  by_cases b5475:k<5490
  · exact extract _ _ _ k ckH5475 (by omega) (by omega)
  by_cases b5490:k<5505
  · exact extract _ _ _ k ckH5490 (by omega) (by omega)
  by_cases b5505:k<5520
  · exact extract _ _ _ k ckH5505 (by omega) (by omega)
  by_cases b5520:k<5535
  · exact extract _ _ _ k ckH5520 (by omega) (by omega)
  by_cases b5535:k<5550
  · exact extract _ _ _ k ckH5535 (by omega) (by omega)
  by_cases b5550:k<5565
  · exact extract _ _ _ k ckH5550 (by omega) (by omega)
  by_cases b5565:k<5580
  · exact extract _ _ _ k ckH5565 (by omega) (by omega)
  by_cases b5580:k<5595
  · exact extract _ _ _ k ckH5580 (by omega) (by omega)
  by_cases b5595:k<5610
  · exact extract _ _ _ k ckH5595 (by omega) (by omega)
  by_cases b5610:k<5625
  · exact extract _ _ _ k ckH5610 (by omega) (by omega)
  by_cases b5625:k<5640
  · exact extract _ _ _ k ckH5625 (by omega) (by omega)
  by_cases b5640:k<5655
  · exact extract _ _ _ k ckH5640 (by omega) (by omega)
  by_cases b5655:k<5670
  · exact extract _ _ _ k ckH5655 (by omega) (by omega)
  by_cases b5670:k<5685
  · exact extract _ _ _ k ckH5670 (by omega) (by omega)
  exact extract _ _ _ k ckH5685 (by omega) (by omega)
end A344388.FineShared
