import FSShared
namespace A344388.FineShared
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2600
theorem ckH3300 : flags nH 3300 15=true :=by decide +kernel
theorem ckH3315 : flags nH 3315 15=true :=by decide +kernel
theorem ckH3330 : flags nH 3330 15=true :=by decide +kernel
theorem ckH3345 : flags nH 3345 15=true :=by decide +kernel
theorem ckH3360 : flags nH 3360 15=true :=by decide +kernel
theorem ckH3375 : flags nH 3375 15=true :=by decide +kernel
theorem ckH3390 : flags nH 3390 15=true :=by decide +kernel
theorem ckH3405 : flags nH 3405 15=true :=by decide +kernel
theorem ckH3420 : flags nH 3420 15=true :=by decide +kernel
theorem ckH3435 : flags nH 3435 15=true :=by decide +kernel
theorem ckH3450 : flags nH 3450 15=true :=by decide +kernel
theorem ckH3465 : flags nH 3465 15=true :=by decide +kernel
theorem ckH3480 : flags nH 3480 15=true :=by decide +kernel
theorem ckH3495 : flags nH 3495 15=true :=by decide +kernel
theorem ckH3510 : flags nH 3510 15=true :=by decide +kernel
theorem ckH3525 : flags nH 3525 15=true :=by decide +kernel
theorem ckH3540 : flags nH 3540 15=true :=by decide +kernel
theorem ckH3555 : flags nH 3555 15=true :=by decide +kernel
theorem ckH3570 : flags nH 3570 15=true :=by decide +kernel
theorem ckH3585 : flags nH 3585 15=true :=by decide +kernel
theorem bFSH11 (k:ℕ)(hk:3300≤k)(hk':k<3600):nH k=true:=by
  by_cases b3300:k<3315
  · exact extract _ _ _ k ckH3300 (by omega) (by omega)
  by_cases b3315:k<3330
  · exact extract _ _ _ k ckH3315 (by omega) (by omega)
  by_cases b3330:k<3345
  · exact extract _ _ _ k ckH3330 (by omega) (by omega)
  by_cases b3345:k<3360
  · exact extract _ _ _ k ckH3345 (by omega) (by omega)
  by_cases b3360:k<3375
  · exact extract _ _ _ k ckH3360 (by omega) (by omega)
  by_cases b3375:k<3390
  · exact extract _ _ _ k ckH3375 (by omega) (by omega)
  by_cases b3390:k<3405
  · exact extract _ _ _ k ckH3390 (by omega) (by omega)
  by_cases b3405:k<3420
  · exact extract _ _ _ k ckH3405 (by omega) (by omega)
  by_cases b3420:k<3435
  · exact extract _ _ _ k ckH3420 (by omega) (by omega)
  by_cases b3435:k<3450
  · exact extract _ _ _ k ckH3435 (by omega) (by omega)
  by_cases b3450:k<3465
  · exact extract _ _ _ k ckH3450 (by omega) (by omega)
  by_cases b3465:k<3480
  · exact extract _ _ _ k ckH3465 (by omega) (by omega)
  by_cases b3480:k<3495
  · exact extract _ _ _ k ckH3480 (by omega) (by omega)
  by_cases b3495:k<3510
  · exact extract _ _ _ k ckH3495 (by omega) (by omega)
  by_cases b3510:k<3525
  · exact extract _ _ _ k ckH3510 (by omega) (by omega)
  by_cases b3525:k<3540
  · exact extract _ _ _ k ckH3525 (by omega) (by omega)
  by_cases b3540:k<3555
  · exact extract _ _ _ k ckH3540 (by omega) (by omega)
  by_cases b3555:k<3570
  · exact extract _ _ _ k ckH3555 (by omega) (by omega)
  by_cases b3570:k<3585
  · exact extract _ _ _ k ckH3570 (by omega) (by omega)
  exact extract _ _ _ k ckH3585 (by omega) (by omega)
end A344388.FineShared
