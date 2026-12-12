import FSShared
namespace A344388.FineShared
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2600
theorem ckH1500 : flags nH 1500 15=true :=by decide +kernel
theorem ckH1515 : flags nH 1515 15=true :=by decide +kernel
theorem ckH1530 : flags nH 1530 15=true :=by decide +kernel
theorem ckH1545 : flags nH 1545 15=true :=by decide +kernel
theorem ckH1560 : flags nH 1560 15=true :=by decide +kernel
theorem ckH1575 : flags nH 1575 15=true :=by decide +kernel
theorem ckH1590 : flags nH 1590 15=true :=by decide +kernel
theorem ckH1605 : flags nH 1605 15=true :=by decide +kernel
theorem ckH1620 : flags nH 1620 15=true :=by decide +kernel
theorem ckH1635 : flags nH 1635 15=true :=by decide +kernel
theorem ckH1650 : flags nH 1650 15=true :=by decide +kernel
theorem ckH1665 : flags nH 1665 15=true :=by decide +kernel
theorem ckH1680 : flags nH 1680 15=true :=by decide +kernel
theorem ckH1695 : flags nH 1695 15=true :=by decide +kernel
theorem ckH1710 : flags nH 1710 15=true :=by decide +kernel
theorem ckH1725 : flags nH 1725 15=true :=by decide +kernel
theorem ckH1740 : flags nH 1740 15=true :=by decide +kernel
theorem ckH1755 : flags nH 1755 15=true :=by decide +kernel
theorem ckH1770 : flags nH 1770 15=true :=by decide +kernel
theorem ckH1785 : flags nH 1785 15=true :=by decide +kernel
theorem bFSH5 (k:ℕ)(hk:1500≤k)(hk':k<1800):nH k=true:=by
  by_cases b1500:k<1515
  · exact extract _ _ _ k ckH1500 (by omega) (by omega)
  by_cases b1515:k<1530
  · exact extract _ _ _ k ckH1515 (by omega) (by omega)
  by_cases b1530:k<1545
  · exact extract _ _ _ k ckH1530 (by omega) (by omega)
  by_cases b1545:k<1560
  · exact extract _ _ _ k ckH1545 (by omega) (by omega)
  by_cases b1560:k<1575
  · exact extract _ _ _ k ckH1560 (by omega) (by omega)
  by_cases b1575:k<1590
  · exact extract _ _ _ k ckH1575 (by omega) (by omega)
  by_cases b1590:k<1605
  · exact extract _ _ _ k ckH1590 (by omega) (by omega)
  by_cases b1605:k<1620
  · exact extract _ _ _ k ckH1605 (by omega) (by omega)
  by_cases b1620:k<1635
  · exact extract _ _ _ k ckH1620 (by omega) (by omega)
  by_cases b1635:k<1650
  · exact extract _ _ _ k ckH1635 (by omega) (by omega)
  by_cases b1650:k<1665
  · exact extract _ _ _ k ckH1650 (by omega) (by omega)
  by_cases b1665:k<1680
  · exact extract _ _ _ k ckH1665 (by omega) (by omega)
  by_cases b1680:k<1695
  · exact extract _ _ _ k ckH1680 (by omega) (by omega)
  by_cases b1695:k<1710
  · exact extract _ _ _ k ckH1695 (by omega) (by omega)
  by_cases b1710:k<1725
  · exact extract _ _ _ k ckH1710 (by omega) (by omega)
  by_cases b1725:k<1740
  · exact extract _ _ _ k ckH1725 (by omega) (by omega)
  by_cases b1740:k<1755
  · exact extract _ _ _ k ckH1740 (by omega) (by omega)
  by_cases b1755:k<1770
  · exact extract _ _ _ k ckH1755 (by omega) (by omega)
  by_cases b1770:k<1785
  · exact extract _ _ _ k ckH1770 (by omega) (by omega)
  exact extract _ _ _ k ckH1785 (by omega) (by omega)
end A344388.FineShared
