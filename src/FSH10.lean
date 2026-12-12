import FSShared
namespace A344388.FineShared
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2600
theorem ckH3000 : flags nH 3000 15=true :=by decide +kernel
theorem ckH3015 : flags nH 3015 15=true :=by decide +kernel
theorem ckH3030 : flags nH 3030 15=true :=by decide +kernel
theorem ckH3045 : flags nH 3045 15=true :=by decide +kernel
theorem ckH3060 : flags nH 3060 15=true :=by decide +kernel
theorem ckH3075 : flags nH 3075 15=true :=by decide +kernel
theorem ckH3090 : flags nH 3090 15=true :=by decide +kernel
theorem ckH3105 : flags nH 3105 15=true :=by decide +kernel
theorem ckH3120 : flags nH 3120 15=true :=by decide +kernel
theorem ckH3135 : flags nH 3135 15=true :=by decide +kernel
theorem ckH3150 : flags nH 3150 15=true :=by decide +kernel
theorem ckH3165 : flags nH 3165 15=true :=by decide +kernel
theorem ckH3180 : flags nH 3180 15=true :=by decide +kernel
theorem ckH3195 : flags nH 3195 15=true :=by decide +kernel
theorem ckH3210 : flags nH 3210 15=true :=by decide +kernel
theorem ckH3225 : flags nH 3225 15=true :=by decide +kernel
theorem ckH3240 : flags nH 3240 15=true :=by decide +kernel
theorem ckH3255 : flags nH 3255 15=true :=by decide +kernel
theorem ckH3270 : flags nH 3270 15=true :=by decide +kernel
theorem ckH3285 : flags nH 3285 15=true :=by decide +kernel
theorem bFSH10 (k:ℕ)(hk:3000≤k)(hk':k<3300):nH k=true:=by
  by_cases b3000:k<3015
  · exact extract _ _ _ k ckH3000 (by omega) (by omega)
  by_cases b3015:k<3030
  · exact extract _ _ _ k ckH3015 (by omega) (by omega)
  by_cases b3030:k<3045
  · exact extract _ _ _ k ckH3030 (by omega) (by omega)
  by_cases b3045:k<3060
  · exact extract _ _ _ k ckH3045 (by omega) (by omega)
  by_cases b3060:k<3075
  · exact extract _ _ _ k ckH3060 (by omega) (by omega)
  by_cases b3075:k<3090
  · exact extract _ _ _ k ckH3075 (by omega) (by omega)
  by_cases b3090:k<3105
  · exact extract _ _ _ k ckH3090 (by omega) (by omega)
  by_cases b3105:k<3120
  · exact extract _ _ _ k ckH3105 (by omega) (by omega)
  by_cases b3120:k<3135
  · exact extract _ _ _ k ckH3120 (by omega) (by omega)
  by_cases b3135:k<3150
  · exact extract _ _ _ k ckH3135 (by omega) (by omega)
  by_cases b3150:k<3165
  · exact extract _ _ _ k ckH3150 (by omega) (by omega)
  by_cases b3165:k<3180
  · exact extract _ _ _ k ckH3165 (by omega) (by omega)
  by_cases b3180:k<3195
  · exact extract _ _ _ k ckH3180 (by omega) (by omega)
  by_cases b3195:k<3210
  · exact extract _ _ _ k ckH3195 (by omega) (by omega)
  by_cases b3210:k<3225
  · exact extract _ _ _ k ckH3210 (by omega) (by omega)
  by_cases b3225:k<3240
  · exact extract _ _ _ k ckH3225 (by omega) (by omega)
  by_cases b3240:k<3255
  · exact extract _ _ _ k ckH3240 (by omega) (by omega)
  by_cases b3255:k<3270
  · exact extract _ _ _ k ckH3255 (by omega) (by omega)
  by_cases b3270:k<3285
  · exact extract _ _ _ k ckH3270 (by omega) (by omega)
  exact extract _ _ _ k ckH3285 (by omega) (by omega)
end A344388.FineShared
