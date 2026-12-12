import FSShared
namespace A344388.FineShared
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2600
theorem ckH5100 : flags nH 5100 15=true :=by decide +kernel
theorem ckH5115 : flags nH 5115 15=true :=by decide +kernel
theorem ckH5130 : flags nH 5130 15=true :=by decide +kernel
theorem ckH5145 : flags nH 5145 15=true :=by decide +kernel
theorem ckH5160 : flags nH 5160 15=true :=by decide +kernel
theorem ckH5175 : flags nH 5175 15=true :=by decide +kernel
theorem ckH5190 : flags nH 5190 15=true :=by decide +kernel
theorem ckH5205 : flags nH 5205 15=true :=by decide +kernel
theorem ckH5220 : flags nH 5220 15=true :=by decide +kernel
theorem ckH5235 : flags nH 5235 15=true :=by decide +kernel
theorem ckH5250 : flags nH 5250 15=true :=by decide +kernel
theorem ckH5265 : flags nH 5265 15=true :=by decide +kernel
theorem ckH5280 : flags nH 5280 15=true :=by decide +kernel
theorem ckH5295 : flags nH 5295 15=true :=by decide +kernel
theorem ckH5310 : flags nH 5310 15=true :=by decide +kernel
theorem ckH5325 : flags nH 5325 15=true :=by decide +kernel
theorem ckH5340 : flags nH 5340 15=true :=by decide +kernel
theorem ckH5355 : flags nH 5355 15=true :=by decide +kernel
theorem ckH5370 : flags nH 5370 15=true :=by decide +kernel
theorem ckH5385 : flags nH 5385 15=true :=by decide +kernel
theorem bFSH17 (k:ℕ)(hk:5100≤k)(hk':k<5400):nH k=true:=by
  by_cases b5100:k<5115
  · exact extract _ _ _ k ckH5100 (by omega) (by omega)
  by_cases b5115:k<5130
  · exact extract _ _ _ k ckH5115 (by omega) (by omega)
  by_cases b5130:k<5145
  · exact extract _ _ _ k ckH5130 (by omega) (by omega)
  by_cases b5145:k<5160
  · exact extract _ _ _ k ckH5145 (by omega) (by omega)
  by_cases b5160:k<5175
  · exact extract _ _ _ k ckH5160 (by omega) (by omega)
  by_cases b5175:k<5190
  · exact extract _ _ _ k ckH5175 (by omega) (by omega)
  by_cases b5190:k<5205
  · exact extract _ _ _ k ckH5190 (by omega) (by omega)
  by_cases b5205:k<5220
  · exact extract _ _ _ k ckH5205 (by omega) (by omega)
  by_cases b5220:k<5235
  · exact extract _ _ _ k ckH5220 (by omega) (by omega)
  by_cases b5235:k<5250
  · exact extract _ _ _ k ckH5235 (by omega) (by omega)
  by_cases b5250:k<5265
  · exact extract _ _ _ k ckH5250 (by omega) (by omega)
  by_cases b5265:k<5280
  · exact extract _ _ _ k ckH5265 (by omega) (by omega)
  by_cases b5280:k<5295
  · exact extract _ _ _ k ckH5280 (by omega) (by omega)
  by_cases b5295:k<5310
  · exact extract _ _ _ k ckH5295 (by omega) (by omega)
  by_cases b5310:k<5325
  · exact extract _ _ _ k ckH5310 (by omega) (by omega)
  by_cases b5325:k<5340
  · exact extract _ _ _ k ckH5325 (by omega) (by omega)
  by_cases b5340:k<5355
  · exact extract _ _ _ k ckH5340 (by omega) (by omega)
  by_cases b5355:k<5370
  · exact extract _ _ _ k ckH5355 (by omega) (by omega)
  by_cases b5370:k<5385
  · exact extract _ _ _ k ckH5370 (by omega) (by omega)
  exact extract _ _ _ k ckH5385 (by omega) (by omega)
end A344388.FineShared
