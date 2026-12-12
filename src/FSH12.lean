import FSShared
namespace A344388.FineShared
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2600
theorem ckH3600 : flags nH 3600 15=true :=by decide +kernel
theorem ckH3615 : flags nH 3615 15=true :=by decide +kernel
theorem ckH3630 : flags nH 3630 15=true :=by decide +kernel
theorem ckH3645 : flags nH 3645 15=true :=by decide +kernel
theorem ckH3660 : flags nH 3660 15=true :=by decide +kernel
theorem ckH3675 : flags nH 3675 15=true :=by decide +kernel
theorem ckH3690 : flags nH 3690 15=true :=by decide +kernel
theorem ckH3705 : flags nH 3705 15=true :=by decide +kernel
theorem ckH3720 : flags nH 3720 15=true :=by decide +kernel
theorem ckH3735 : flags nH 3735 15=true :=by decide +kernel
theorem ckH3750 : flags nH 3750 15=true :=by decide +kernel
theorem ckH3765 : flags nH 3765 15=true :=by decide +kernel
theorem ckH3780 : flags nH 3780 15=true :=by decide +kernel
theorem ckH3795 : flags nH 3795 15=true :=by decide +kernel
theorem ckH3810 : flags nH 3810 15=true :=by decide +kernel
theorem ckH3825 : flags nH 3825 15=true :=by decide +kernel
theorem ckH3840 : flags nH 3840 15=true :=by decide +kernel
theorem ckH3855 : flags nH 3855 15=true :=by decide +kernel
theorem ckH3870 : flags nH 3870 15=true :=by decide +kernel
theorem ckH3885 : flags nH 3885 15=true :=by decide +kernel
theorem bFSH12 (k:ℕ)(hk:3600≤k)(hk':k<3900):nH k=true:=by
  by_cases b3600:k<3615
  · exact extract _ _ _ k ckH3600 (by omega) (by omega)
  by_cases b3615:k<3630
  · exact extract _ _ _ k ckH3615 (by omega) (by omega)
  by_cases b3630:k<3645
  · exact extract _ _ _ k ckH3630 (by omega) (by omega)
  by_cases b3645:k<3660
  · exact extract _ _ _ k ckH3645 (by omega) (by omega)
  by_cases b3660:k<3675
  · exact extract _ _ _ k ckH3660 (by omega) (by omega)
  by_cases b3675:k<3690
  · exact extract _ _ _ k ckH3675 (by omega) (by omega)
  by_cases b3690:k<3705
  · exact extract _ _ _ k ckH3690 (by omega) (by omega)
  by_cases b3705:k<3720
  · exact extract _ _ _ k ckH3705 (by omega) (by omega)
  by_cases b3720:k<3735
  · exact extract _ _ _ k ckH3720 (by omega) (by omega)
  by_cases b3735:k<3750
  · exact extract _ _ _ k ckH3735 (by omega) (by omega)
  by_cases b3750:k<3765
  · exact extract _ _ _ k ckH3750 (by omega) (by omega)
  by_cases b3765:k<3780
  · exact extract _ _ _ k ckH3765 (by omega) (by omega)
  by_cases b3780:k<3795
  · exact extract _ _ _ k ckH3780 (by omega) (by omega)
  by_cases b3795:k<3810
  · exact extract _ _ _ k ckH3795 (by omega) (by omega)
  by_cases b3810:k<3825
  · exact extract _ _ _ k ckH3810 (by omega) (by omega)
  by_cases b3825:k<3840
  · exact extract _ _ _ k ckH3825 (by omega) (by omega)
  by_cases b3840:k<3855
  · exact extract _ _ _ k ckH3840 (by omega) (by omega)
  by_cases b3855:k<3870
  · exact extract _ _ _ k ckH3855 (by omega) (by omega)
  by_cases b3870:k<3885
  · exact extract _ _ _ k ckH3870 (by omega) (by omega)
  exact extract _ _ _ k ckH3885 (by omega) (by omega)
end A344388.FineShared
