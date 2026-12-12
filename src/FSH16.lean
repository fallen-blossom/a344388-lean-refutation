import FSShared
namespace A344388.FineShared
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2600
theorem ckH4800 : flags nH 4800 15=true :=by decide +kernel
theorem ckH4815 : flags nH 4815 15=true :=by decide +kernel
theorem ckH4830 : flags nH 4830 15=true :=by decide +kernel
theorem ckH4845 : flags nH 4845 15=true :=by decide +kernel
theorem ckH4860 : flags nH 4860 15=true :=by decide +kernel
theorem ckH4875 : flags nH 4875 15=true :=by decide +kernel
theorem ckH4890 : flags nH 4890 15=true :=by decide +kernel
theorem ckH4905 : flags nH 4905 15=true :=by decide +kernel
theorem ckH4920 : flags nH 4920 15=true :=by decide +kernel
theorem ckH4935 : flags nH 4935 15=true :=by decide +kernel
theorem ckH4950 : flags nH 4950 15=true :=by decide +kernel
theorem ckH4965 : flags nH 4965 15=true :=by decide +kernel
theorem ckH4980 : flags nH 4980 15=true :=by decide +kernel
theorem ckH4995 : flags nH 4995 15=true :=by decide +kernel
theorem ckH5010 : flags nH 5010 15=true :=by decide +kernel
theorem ckH5025 : flags nH 5025 15=true :=by decide +kernel
theorem ckH5040 : flags nH 5040 15=true :=by decide +kernel
theorem ckH5055 : flags nH 5055 15=true :=by decide +kernel
theorem ckH5070 : flags nH 5070 15=true :=by decide +kernel
theorem ckH5085 : flags nH 5085 15=true :=by decide +kernel
theorem bFSH16 (k:ℕ)(hk:4800≤k)(hk':k<5100):nH k=true:=by
  by_cases b4800:k<4815
  · exact extract _ _ _ k ckH4800 (by omega) (by omega)
  by_cases b4815:k<4830
  · exact extract _ _ _ k ckH4815 (by omega) (by omega)
  by_cases b4830:k<4845
  · exact extract _ _ _ k ckH4830 (by omega) (by omega)
  by_cases b4845:k<4860
  · exact extract _ _ _ k ckH4845 (by omega) (by omega)
  by_cases b4860:k<4875
  · exact extract _ _ _ k ckH4860 (by omega) (by omega)
  by_cases b4875:k<4890
  · exact extract _ _ _ k ckH4875 (by omega) (by omega)
  by_cases b4890:k<4905
  · exact extract _ _ _ k ckH4890 (by omega) (by omega)
  by_cases b4905:k<4920
  · exact extract _ _ _ k ckH4905 (by omega) (by omega)
  by_cases b4920:k<4935
  · exact extract _ _ _ k ckH4920 (by omega) (by omega)
  by_cases b4935:k<4950
  · exact extract _ _ _ k ckH4935 (by omega) (by omega)
  by_cases b4950:k<4965
  · exact extract _ _ _ k ckH4950 (by omega) (by omega)
  by_cases b4965:k<4980
  · exact extract _ _ _ k ckH4965 (by omega) (by omega)
  by_cases b4980:k<4995
  · exact extract _ _ _ k ckH4980 (by omega) (by omega)
  by_cases b4995:k<5010
  · exact extract _ _ _ k ckH4995 (by omega) (by omega)
  by_cases b5010:k<5025
  · exact extract _ _ _ k ckH5010 (by omega) (by omega)
  by_cases b5025:k<5040
  · exact extract _ _ _ k ckH5025 (by omega) (by omega)
  by_cases b5040:k<5055
  · exact extract _ _ _ k ckH5040 (by omega) (by omega)
  by_cases b5055:k<5070
  · exact extract _ _ _ k ckH5055 (by omega) (by omega)
  by_cases b5070:k<5085
  · exact extract _ _ _ k ckH5070 (by omega) (by omega)
  exact extract _ _ _ k ckH5085 (by omega) (by omega)
end A344388.FineShared
