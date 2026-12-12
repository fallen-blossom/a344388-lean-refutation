import FSShared
namespace A344388.FineShared
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2600
theorem ckH4500 : flags nH 4500 15=true :=by decide +kernel
theorem ckH4515 : flags nH 4515 15=true :=by decide +kernel
theorem ckH4530 : flags nH 4530 15=true :=by decide +kernel
theorem ckH4545 : flags nH 4545 15=true :=by decide +kernel
theorem ckH4560 : flags nH 4560 15=true :=by decide +kernel
theorem ckH4575 : flags nH 4575 15=true :=by decide +kernel
theorem ckH4590 : flags nH 4590 15=true :=by decide +kernel
theorem ckH4605 : flags nH 4605 15=true :=by decide +kernel
theorem ckH4620 : flags nH 4620 15=true :=by decide +kernel
theorem ckH4635 : flags nH 4635 15=true :=by decide +kernel
theorem ckH4650 : flags nH 4650 15=true :=by decide +kernel
theorem ckH4665 : flags nH 4665 15=true :=by decide +kernel
theorem ckH4680 : flags nH 4680 15=true :=by decide +kernel
theorem ckH4695 : flags nH 4695 15=true :=by decide +kernel
theorem ckH4710 : flags nH 4710 15=true :=by decide +kernel
theorem ckH4725 : flags nH 4725 15=true :=by decide +kernel
theorem ckH4740 : flags nH 4740 15=true :=by decide +kernel
theorem ckH4755 : flags nH 4755 15=true :=by decide +kernel
theorem ckH4770 : flags nH 4770 15=true :=by decide +kernel
theorem ckH4785 : flags nH 4785 15=true :=by decide +kernel
theorem bFSH15 (k:ℕ)(hk:4500≤k)(hk':k<4800):nH k=true:=by
  by_cases b4500:k<4515
  · exact extract _ _ _ k ckH4500 (by omega) (by omega)
  by_cases b4515:k<4530
  · exact extract _ _ _ k ckH4515 (by omega) (by omega)
  by_cases b4530:k<4545
  · exact extract _ _ _ k ckH4530 (by omega) (by omega)
  by_cases b4545:k<4560
  · exact extract _ _ _ k ckH4545 (by omega) (by omega)
  by_cases b4560:k<4575
  · exact extract _ _ _ k ckH4560 (by omega) (by omega)
  by_cases b4575:k<4590
  · exact extract _ _ _ k ckH4575 (by omega) (by omega)
  by_cases b4590:k<4605
  · exact extract _ _ _ k ckH4590 (by omega) (by omega)
  by_cases b4605:k<4620
  · exact extract _ _ _ k ckH4605 (by omega) (by omega)
  by_cases b4620:k<4635
  · exact extract _ _ _ k ckH4620 (by omega) (by omega)
  by_cases b4635:k<4650
  · exact extract _ _ _ k ckH4635 (by omega) (by omega)
  by_cases b4650:k<4665
  · exact extract _ _ _ k ckH4650 (by omega) (by omega)
  by_cases b4665:k<4680
  · exact extract _ _ _ k ckH4665 (by omega) (by omega)
  by_cases b4680:k<4695
  · exact extract _ _ _ k ckH4680 (by omega) (by omega)
  by_cases b4695:k<4710
  · exact extract _ _ _ k ckH4695 (by omega) (by omega)
  by_cases b4710:k<4725
  · exact extract _ _ _ k ckH4710 (by omega) (by omega)
  by_cases b4725:k<4740
  · exact extract _ _ _ k ckH4725 (by omega) (by omega)
  by_cases b4740:k<4755
  · exact extract _ _ _ k ckH4740 (by omega) (by omega)
  by_cases b4755:k<4770
  · exact extract _ _ _ k ckH4755 (by omega) (by omega)
  by_cases b4770:k<4785
  · exact extract _ _ _ k ckH4770 (by omega) (by omega)
  exact extract _ _ _ k ckH4785 (by omega) (by omega)
end A344388.FineShared
