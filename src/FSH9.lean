import FSShared
namespace A344388.FineShared
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2600
theorem ckH2700 : flags nH 2700 15=true :=by decide +kernel
theorem ckH2715 : flags nH 2715 15=true :=by decide +kernel
theorem ckH2730 : flags nH 2730 15=true :=by decide +kernel
theorem ckH2745 : flags nH 2745 15=true :=by decide +kernel
theorem ckH2760 : flags nH 2760 15=true :=by decide +kernel
theorem ckH2775 : flags nH 2775 15=true :=by decide +kernel
theorem ckH2790 : flags nH 2790 15=true :=by decide +kernel
theorem ckH2805 : flags nH 2805 15=true :=by decide +kernel
theorem ckH2820 : flags nH 2820 15=true :=by decide +kernel
theorem ckH2835 : flags nH 2835 15=true :=by decide +kernel
theorem ckH2850 : flags nH 2850 15=true :=by decide +kernel
theorem ckH2865 : flags nH 2865 15=true :=by decide +kernel
theorem ckH2880 : flags nH 2880 15=true :=by decide +kernel
theorem ckH2895 : flags nH 2895 15=true :=by decide +kernel
theorem ckH2910 : flags nH 2910 15=true :=by decide +kernel
theorem ckH2925 : flags nH 2925 15=true :=by decide +kernel
theorem ckH2940 : flags nH 2940 15=true :=by decide +kernel
theorem ckH2955 : flags nH 2955 15=true :=by decide +kernel
theorem ckH2970 : flags nH 2970 15=true :=by decide +kernel
theorem ckH2985 : flags nH 2985 15=true :=by decide +kernel
theorem bFSH9 (k:ℕ)(hk:2700≤k)(hk':k<3000):nH k=true:=by
  by_cases b2700:k<2715
  · exact extract _ _ _ k ckH2700 (by omega) (by omega)
  by_cases b2715:k<2730
  · exact extract _ _ _ k ckH2715 (by omega) (by omega)
  by_cases b2730:k<2745
  · exact extract _ _ _ k ckH2730 (by omega) (by omega)
  by_cases b2745:k<2760
  · exact extract _ _ _ k ckH2745 (by omega) (by omega)
  by_cases b2760:k<2775
  · exact extract _ _ _ k ckH2760 (by omega) (by omega)
  by_cases b2775:k<2790
  · exact extract _ _ _ k ckH2775 (by omega) (by omega)
  by_cases b2790:k<2805
  · exact extract _ _ _ k ckH2790 (by omega) (by omega)
  by_cases b2805:k<2820
  · exact extract _ _ _ k ckH2805 (by omega) (by omega)
  by_cases b2820:k<2835
  · exact extract _ _ _ k ckH2820 (by omega) (by omega)
  by_cases b2835:k<2850
  · exact extract _ _ _ k ckH2835 (by omega) (by omega)
  by_cases b2850:k<2865
  · exact extract _ _ _ k ckH2850 (by omega) (by omega)
  by_cases b2865:k<2880
  · exact extract _ _ _ k ckH2865 (by omega) (by omega)
  by_cases b2880:k<2895
  · exact extract _ _ _ k ckH2880 (by omega) (by omega)
  by_cases b2895:k<2910
  · exact extract _ _ _ k ckH2895 (by omega) (by omega)
  by_cases b2910:k<2925
  · exact extract _ _ _ k ckH2910 (by omega) (by omega)
  by_cases b2925:k<2940
  · exact extract _ _ _ k ckH2925 (by omega) (by omega)
  by_cases b2940:k<2955
  · exact extract _ _ _ k ckH2940 (by omega) (by omega)
  by_cases b2955:k<2970
  · exact extract _ _ _ k ckH2955 (by omega) (by omega)
  by_cases b2970:k<2985
  · exact extract _ _ _ k ckH2970 (by omega) (by omega)
  exact extract _ _ _ k ckH2985 (by omega) (by omega)
end A344388.FineShared
