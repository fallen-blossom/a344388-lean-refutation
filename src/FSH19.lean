import FSShared
namespace A344388.FineShared
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2600
theorem ckH5700 : flags nH 5700 15=true :=by decide +kernel
theorem ckH5715 : flags nH 5715 15=true :=by decide +kernel
theorem ckH5730 : flags nH 5730 15=true :=by decide +kernel
theorem ckH5745 : flags nH 5745 15=true :=by decide +kernel
theorem ckH5760 : flags nH 5760 15=true :=by decide +kernel
theorem ckH5775 : flags nH 5775 15=true :=by decide +kernel
theorem ckH5790 : flags nH 5790 15=true :=by decide +kernel
theorem ckH5805 : flags nH 5805 15=true :=by decide +kernel
theorem ckH5820 : flags nH 5820 15=true :=by decide +kernel
theorem ckH5835 : flags nH 5835 15=true :=by decide +kernel
theorem ckH5850 : flags nH 5850 15=true :=by decide +kernel
theorem ckH5865 : flags nH 5865 15=true :=by decide +kernel
theorem ckH5880 : flags nH 5880 15=true :=by decide +kernel
theorem ckH5895 : flags nH 5895 15=true :=by decide +kernel
theorem ckH5910 : flags nH 5910 15=true :=by decide +kernel
theorem ckH5925 : flags nH 5925 15=true :=by decide +kernel
theorem ckH5940 : flags nH 5940 15=true :=by decide +kernel
theorem ckH5955 : flags nH 5955 15=true :=by decide +kernel
theorem ckH5970 : flags nH 5970 11=true :=by decide +kernel
theorem bFSH19 (k:ℕ)(hk:5700≤k)(hk':k<5981):nH k=true:=by
  by_cases b5700:k<5715
  · exact extract _ _ _ k ckH5700 (by omega) (by omega)
  by_cases b5715:k<5730
  · exact extract _ _ _ k ckH5715 (by omega) (by omega)
  by_cases b5730:k<5745
  · exact extract _ _ _ k ckH5730 (by omega) (by omega)
  by_cases b5745:k<5760
  · exact extract _ _ _ k ckH5745 (by omega) (by omega)
  by_cases b5760:k<5775
  · exact extract _ _ _ k ckH5760 (by omega) (by omega)
  by_cases b5775:k<5790
  · exact extract _ _ _ k ckH5775 (by omega) (by omega)
  by_cases b5790:k<5805
  · exact extract _ _ _ k ckH5790 (by omega) (by omega)
  by_cases b5805:k<5820
  · exact extract _ _ _ k ckH5805 (by omega) (by omega)
  by_cases b5820:k<5835
  · exact extract _ _ _ k ckH5820 (by omega) (by omega)
  by_cases b5835:k<5850
  · exact extract _ _ _ k ckH5835 (by omega) (by omega)
  by_cases b5850:k<5865
  · exact extract _ _ _ k ckH5850 (by omega) (by omega)
  by_cases b5865:k<5880
  · exact extract _ _ _ k ckH5865 (by omega) (by omega)
  by_cases b5880:k<5895
  · exact extract _ _ _ k ckH5880 (by omega) (by omega)
  by_cases b5895:k<5910
  · exact extract _ _ _ k ckH5895 (by omega) (by omega)
  by_cases b5910:k<5925
  · exact extract _ _ _ k ckH5910 (by omega) (by omega)
  by_cases b5925:k<5940
  · exact extract _ _ _ k ckH5925 (by omega) (by omega)
  by_cases b5940:k<5955
  · exact extract _ _ _ k ckH5940 (by omega) (by omega)
  by_cases b5955:k<5970
  · exact extract _ _ _ k ckH5955 (by omega) (by omega)
  exact extract _ _ _ k ckH5970 (by omega) (by omega)
end A344388.FineShared
