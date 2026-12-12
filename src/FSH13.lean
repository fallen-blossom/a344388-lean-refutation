import FSShared
namespace A344388.FineShared
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2600
theorem ckH3900 : flags nH 3900 15=true :=by decide +kernel
theorem ckH3915 : flags nH 3915 15=true :=by decide +kernel
theorem ckH3930 : flags nH 3930 15=true :=by decide +kernel
theorem ckH3945 : flags nH 3945 15=true :=by decide +kernel
theorem ckH3960 : flags nH 3960 15=true :=by decide +kernel
theorem ckH3975 : flags nH 3975 15=true :=by decide +kernel
theorem ckH3990 : flags nH 3990 15=true :=by decide +kernel
theorem ckH4005 : flags nH 4005 15=true :=by decide +kernel
theorem ckH4020 : flags nH 4020 15=true :=by decide +kernel
theorem ckH4035 : flags nH 4035 15=true :=by decide +kernel
theorem ckH4050 : flags nH 4050 15=true :=by decide +kernel
theorem ckH4065 : flags nH 4065 15=true :=by decide +kernel
theorem ckH4080 : flags nH 4080 15=true :=by decide +kernel
theorem ckH4095 : flags nH 4095 15=true :=by decide +kernel
theorem ckH4110 : flags nH 4110 15=true :=by decide +kernel
theorem ckH4125 : flags nH 4125 15=true :=by decide +kernel
theorem ckH4140 : flags nH 4140 15=true :=by decide +kernel
theorem ckH4155 : flags nH 4155 15=true :=by decide +kernel
theorem ckH4170 : flags nH 4170 15=true :=by decide +kernel
theorem ckH4185 : flags nH 4185 15=true :=by decide +kernel
theorem bFSH13 (k:ℕ)(hk:3900≤k)(hk':k<4200):nH k=true:=by
  by_cases b3900:k<3915
  · exact extract _ _ _ k ckH3900 (by omega) (by omega)
  by_cases b3915:k<3930
  · exact extract _ _ _ k ckH3915 (by omega) (by omega)
  by_cases b3930:k<3945
  · exact extract _ _ _ k ckH3930 (by omega) (by omega)
  by_cases b3945:k<3960
  · exact extract _ _ _ k ckH3945 (by omega) (by omega)
  by_cases b3960:k<3975
  · exact extract _ _ _ k ckH3960 (by omega) (by omega)
  by_cases b3975:k<3990
  · exact extract _ _ _ k ckH3975 (by omega) (by omega)
  by_cases b3990:k<4005
  · exact extract _ _ _ k ckH3990 (by omega) (by omega)
  by_cases b4005:k<4020
  · exact extract _ _ _ k ckH4005 (by omega) (by omega)
  by_cases b4020:k<4035
  · exact extract _ _ _ k ckH4020 (by omega) (by omega)
  by_cases b4035:k<4050
  · exact extract _ _ _ k ckH4035 (by omega) (by omega)
  by_cases b4050:k<4065
  · exact extract _ _ _ k ckH4050 (by omega) (by omega)
  by_cases b4065:k<4080
  · exact extract _ _ _ k ckH4065 (by omega) (by omega)
  by_cases b4080:k<4095
  · exact extract _ _ _ k ckH4080 (by omega) (by omega)
  by_cases b4095:k<4110
  · exact extract _ _ _ k ckH4095 (by omega) (by omega)
  by_cases b4110:k<4125
  · exact extract _ _ _ k ckH4110 (by omega) (by omega)
  by_cases b4125:k<4140
  · exact extract _ _ _ k ckH4125 (by omega) (by omega)
  by_cases b4140:k<4155
  · exact extract _ _ _ k ckH4140 (by omega) (by omega)
  by_cases b4155:k<4170
  · exact extract _ _ _ k ckH4155 (by omega) (by omega)
  by_cases b4170:k<4185
  · exact extract _ _ _ k ckH4170 (by omega) (by omega)
  exact extract _ _ _ k ckH4185 (by omega) (by omega)
end A344388.FineShared
