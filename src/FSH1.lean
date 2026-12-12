import FSShared
namespace A344388.FineShared
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2600
theorem ckH300 : flags nH 300 15=true :=by decide +kernel
theorem ckH315 : flags nH 315 15=true :=by decide +kernel
theorem ckH330 : flags nH 330 15=true :=by decide +kernel
theorem ckH345 : flags nH 345 15=true :=by decide +kernel
theorem ckH360 : flags nH 360 15=true :=by decide +kernel
theorem ckH375 : flags nH 375 15=true :=by decide +kernel
theorem ckH390 : flags nH 390 15=true :=by decide +kernel
theorem ckH405 : flags nH 405 15=true :=by decide +kernel
theorem ckH420 : flags nH 420 15=true :=by decide +kernel
theorem ckH435 : flags nH 435 15=true :=by decide +kernel
theorem ckH450 : flags nH 450 15=true :=by decide +kernel
theorem ckH465 : flags nH 465 15=true :=by decide +kernel
theorem ckH480 : flags nH 480 15=true :=by decide +kernel
theorem ckH495 : flags nH 495 15=true :=by decide +kernel
theorem ckH510 : flags nH 510 15=true :=by decide +kernel
theorem ckH525 : flags nH 525 15=true :=by decide +kernel
theorem ckH540 : flags nH 540 15=true :=by decide +kernel
theorem ckH555 : flags nH 555 15=true :=by decide +kernel
theorem ckH570 : flags nH 570 15=true :=by decide +kernel
theorem ckH585 : flags nH 585 15=true :=by decide +kernel
theorem bFSH1 (k:ℕ)(hk:300≤k)(hk':k<600):nH k=true:=by
  by_cases b300:k<315
  · exact extract _ _ _ k ckH300 (by omega) (by omega)
  by_cases b315:k<330
  · exact extract _ _ _ k ckH315 (by omega) (by omega)
  by_cases b330:k<345
  · exact extract _ _ _ k ckH330 (by omega) (by omega)
  by_cases b345:k<360
  · exact extract _ _ _ k ckH345 (by omega) (by omega)
  by_cases b360:k<375
  · exact extract _ _ _ k ckH360 (by omega) (by omega)
  by_cases b375:k<390
  · exact extract _ _ _ k ckH375 (by omega) (by omega)
  by_cases b390:k<405
  · exact extract _ _ _ k ckH390 (by omega) (by omega)
  by_cases b405:k<420
  · exact extract _ _ _ k ckH405 (by omega) (by omega)
  by_cases b420:k<435
  · exact extract _ _ _ k ckH420 (by omega) (by omega)
  by_cases b435:k<450
  · exact extract _ _ _ k ckH435 (by omega) (by omega)
  by_cases b450:k<465
  · exact extract _ _ _ k ckH450 (by omega) (by omega)
  by_cases b465:k<480
  · exact extract _ _ _ k ckH465 (by omega) (by omega)
  by_cases b480:k<495
  · exact extract _ _ _ k ckH480 (by omega) (by omega)
  by_cases b495:k<510
  · exact extract _ _ _ k ckH495 (by omega) (by omega)
  by_cases b510:k<525
  · exact extract _ _ _ k ckH510 (by omega) (by omega)
  by_cases b525:k<540
  · exact extract _ _ _ k ckH525 (by omega) (by omega)
  by_cases b540:k<555
  · exact extract _ _ _ k ckH540 (by omega) (by omega)
  by_cases b555:k<570
  · exact extract _ _ _ k ckH555 (by omega) (by omega)
  by_cases b570:k<585
  · exact extract _ _ _ k ckH570 (by omega) (by omega)
  exact extract _ _ _ k ckH585 (by omega) (by omega)
end A344388.FineShared
