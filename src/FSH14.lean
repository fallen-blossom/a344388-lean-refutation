import FSShared
namespace A344388.FineShared
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2600
theorem ckH4200 : flags nH 4200 15=true :=by decide +kernel
theorem ckH4215 : flags nH 4215 15=true :=by decide +kernel
theorem ckH4230 : flags nH 4230 15=true :=by decide +kernel
theorem ckH4245 : flags nH 4245 15=true :=by decide +kernel
theorem ckH4260 : flags nH 4260 15=true :=by decide +kernel
theorem ckH4275 : flags nH 4275 15=true :=by decide +kernel
theorem ckH4290 : flags nH 4290 15=true :=by decide +kernel
theorem ckH4305 : flags nH 4305 15=true :=by decide +kernel
theorem ckH4320 : flags nH 4320 15=true :=by decide +kernel
theorem ckH4335 : flags nH 4335 15=true :=by decide +kernel
theorem ckH4350 : flags nH 4350 15=true :=by decide +kernel
theorem ckH4365 : flags nH 4365 15=true :=by decide +kernel
theorem ckH4380 : flags nH 4380 15=true :=by decide +kernel
theorem ckH4395 : flags nH 4395 15=true :=by decide +kernel
theorem ckH4410 : flags nH 4410 15=true :=by decide +kernel
theorem ckH4425 : flags nH 4425 15=true :=by decide +kernel
theorem ckH4440 : flags nH 4440 15=true :=by decide +kernel
theorem ckH4455 : flags nH 4455 15=true :=by decide +kernel
theorem ckH4470 : flags nH 4470 15=true :=by decide +kernel
theorem ckH4485 : flags nH 4485 15=true :=by decide +kernel
theorem bFSH14 (k:ℕ)(hk:4200≤k)(hk':k<4500):nH k=true:=by
  by_cases b4200:k<4215
  · exact extract _ _ _ k ckH4200 (by omega) (by omega)
  by_cases b4215:k<4230
  · exact extract _ _ _ k ckH4215 (by omega) (by omega)
  by_cases b4230:k<4245
  · exact extract _ _ _ k ckH4230 (by omega) (by omega)
  by_cases b4245:k<4260
  · exact extract _ _ _ k ckH4245 (by omega) (by omega)
  by_cases b4260:k<4275
  · exact extract _ _ _ k ckH4260 (by omega) (by omega)
  by_cases b4275:k<4290
  · exact extract _ _ _ k ckH4275 (by omega) (by omega)
  by_cases b4290:k<4305
  · exact extract _ _ _ k ckH4290 (by omega) (by omega)
  by_cases b4305:k<4320
  · exact extract _ _ _ k ckH4305 (by omega) (by omega)
  by_cases b4320:k<4335
  · exact extract _ _ _ k ckH4320 (by omega) (by omega)
  by_cases b4335:k<4350
  · exact extract _ _ _ k ckH4335 (by omega) (by omega)
  by_cases b4350:k<4365
  · exact extract _ _ _ k ckH4350 (by omega) (by omega)
  by_cases b4365:k<4380
  · exact extract _ _ _ k ckH4365 (by omega) (by omega)
  by_cases b4380:k<4395
  · exact extract _ _ _ k ckH4380 (by omega) (by omega)
  by_cases b4395:k<4410
  · exact extract _ _ _ k ckH4395 (by omega) (by omega)
  by_cases b4410:k<4425
  · exact extract _ _ _ k ckH4410 (by omega) (by omega)
  by_cases b4425:k<4440
  · exact extract _ _ _ k ckH4425 (by omega) (by omega)
  by_cases b4440:k<4455
  · exact extract _ _ _ k ckH4440 (by omega) (by omega)
  by_cases b4455:k<4470
  · exact extract _ _ _ k ckH4455 (by omega) (by omega)
  by_cases b4470:k<4485
  · exact extract _ _ _ k ckH4470 (by omega) (by omega)
  exact extract _ _ _ k ckH4485 (by omega) (by omega)
end A344388.FineShared
