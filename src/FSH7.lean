import FSShared
namespace A344388.FineShared
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2600
theorem ckH2100 : flags nH 2100 15=true :=by decide +kernel
theorem ckH2115 : flags nH 2115 15=true :=by decide +kernel
theorem ckH2130 : flags nH 2130 15=true :=by decide +kernel
theorem ckH2145 : flags nH 2145 15=true :=by decide +kernel
theorem ckH2160 : flags nH 2160 15=true :=by decide +kernel
theorem ckH2175 : flags nH 2175 15=true :=by decide +kernel
theorem ckH2190 : flags nH 2190 15=true :=by decide +kernel
theorem ckH2205 : flags nH 2205 15=true :=by decide +kernel
theorem ckH2220 : flags nH 2220 15=true :=by decide +kernel
theorem ckH2235 : flags nH 2235 15=true :=by decide +kernel
theorem ckH2250 : flags nH 2250 15=true :=by decide +kernel
theorem ckH2265 : flags nH 2265 15=true :=by decide +kernel
theorem ckH2280 : flags nH 2280 15=true :=by decide +kernel
theorem ckH2295 : flags nH 2295 15=true :=by decide +kernel
theorem ckH2310 : flags nH 2310 15=true :=by decide +kernel
theorem ckH2325 : flags nH 2325 15=true :=by decide +kernel
theorem ckH2340 : flags nH 2340 15=true :=by decide +kernel
theorem ckH2355 : flags nH 2355 15=true :=by decide +kernel
theorem ckH2370 : flags nH 2370 15=true :=by decide +kernel
theorem ckH2385 : flags nH 2385 15=true :=by decide +kernel
theorem bFSH7 (k:ℕ)(hk:2100≤k)(hk':k<2400):nH k=true:=by
  by_cases b2100:k<2115
  · exact extract _ _ _ k ckH2100 (by omega) (by omega)
  by_cases b2115:k<2130
  · exact extract _ _ _ k ckH2115 (by omega) (by omega)
  by_cases b2130:k<2145
  · exact extract _ _ _ k ckH2130 (by omega) (by omega)
  by_cases b2145:k<2160
  · exact extract _ _ _ k ckH2145 (by omega) (by omega)
  by_cases b2160:k<2175
  · exact extract _ _ _ k ckH2160 (by omega) (by omega)
  by_cases b2175:k<2190
  · exact extract _ _ _ k ckH2175 (by omega) (by omega)
  by_cases b2190:k<2205
  · exact extract _ _ _ k ckH2190 (by omega) (by omega)
  by_cases b2205:k<2220
  · exact extract _ _ _ k ckH2205 (by omega) (by omega)
  by_cases b2220:k<2235
  · exact extract _ _ _ k ckH2220 (by omega) (by omega)
  by_cases b2235:k<2250
  · exact extract _ _ _ k ckH2235 (by omega) (by omega)
  by_cases b2250:k<2265
  · exact extract _ _ _ k ckH2250 (by omega) (by omega)
  by_cases b2265:k<2280
  · exact extract _ _ _ k ckH2265 (by omega) (by omega)
  by_cases b2280:k<2295
  · exact extract _ _ _ k ckH2280 (by omega) (by omega)
  by_cases b2295:k<2310
  · exact extract _ _ _ k ckH2295 (by omega) (by omega)
  by_cases b2310:k<2325
  · exact extract _ _ _ k ckH2310 (by omega) (by omega)
  by_cases b2325:k<2340
  · exact extract _ _ _ k ckH2325 (by omega) (by omega)
  by_cases b2340:k<2355
  · exact extract _ _ _ k ckH2340 (by omega) (by omega)
  by_cases b2355:k<2370
  · exact extract _ _ _ k ckH2355 (by omega) (by omega)
  by_cases b2370:k<2385
  · exact extract _ _ _ k ckH2370 (by omega) (by omega)
  exact extract _ _ _ k ckH2385 (by omega) (by omega)
end A344388.FineShared
