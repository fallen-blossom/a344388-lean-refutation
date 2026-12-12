import FSShared
namespace A344388.FineShared
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2600
theorem ckH1200 : flags nH 1200 15=true :=by decide +kernel
theorem ckH1215 : flags nH 1215 15=true :=by decide +kernel
theorem ckH1230 : flags nH 1230 15=true :=by decide +kernel
theorem ckH1245 : flags nH 1245 15=true :=by decide +kernel
theorem ckH1260 : flags nH 1260 15=true :=by decide +kernel
theorem ckH1275 : flags nH 1275 15=true :=by decide +kernel
theorem ckH1290 : flags nH 1290 15=true :=by decide +kernel
theorem ckH1305 : flags nH 1305 15=true :=by decide +kernel
theorem ckH1320 : flags nH 1320 15=true :=by decide +kernel
theorem ckH1335 : flags nH 1335 15=true :=by decide +kernel
theorem ckH1350 : flags nH 1350 15=true :=by decide +kernel
theorem ckH1365 : flags nH 1365 15=true :=by decide +kernel
theorem ckH1380 : flags nH 1380 15=true :=by decide +kernel
theorem ckH1395 : flags nH 1395 15=true :=by decide +kernel
theorem ckH1410 : flags nH 1410 15=true :=by decide +kernel
theorem ckH1425 : flags nH 1425 15=true :=by decide +kernel
theorem ckH1440 : flags nH 1440 15=true :=by decide +kernel
theorem ckH1455 : flags nH 1455 15=true :=by decide +kernel
theorem ckH1470 : flags nH 1470 15=true :=by decide +kernel
theorem ckH1485 : flags nH 1485 15=true :=by decide +kernel
theorem bFSH4 (k:ℕ)(hk:1200≤k)(hk':k<1500):nH k=true:=by
  by_cases b1200:k<1215
  · exact extract _ _ _ k ckH1200 (by omega) (by omega)
  by_cases b1215:k<1230
  · exact extract _ _ _ k ckH1215 (by omega) (by omega)
  by_cases b1230:k<1245
  · exact extract _ _ _ k ckH1230 (by omega) (by omega)
  by_cases b1245:k<1260
  · exact extract _ _ _ k ckH1245 (by omega) (by omega)
  by_cases b1260:k<1275
  · exact extract _ _ _ k ckH1260 (by omega) (by omega)
  by_cases b1275:k<1290
  · exact extract _ _ _ k ckH1275 (by omega) (by omega)
  by_cases b1290:k<1305
  · exact extract _ _ _ k ckH1290 (by omega) (by omega)
  by_cases b1305:k<1320
  · exact extract _ _ _ k ckH1305 (by omega) (by omega)
  by_cases b1320:k<1335
  · exact extract _ _ _ k ckH1320 (by omega) (by omega)
  by_cases b1335:k<1350
  · exact extract _ _ _ k ckH1335 (by omega) (by omega)
  by_cases b1350:k<1365
  · exact extract _ _ _ k ckH1350 (by omega) (by omega)
  by_cases b1365:k<1380
  · exact extract _ _ _ k ckH1365 (by omega) (by omega)
  by_cases b1380:k<1395
  · exact extract _ _ _ k ckH1380 (by omega) (by omega)
  by_cases b1395:k<1410
  · exact extract _ _ _ k ckH1395 (by omega) (by omega)
  by_cases b1410:k<1425
  · exact extract _ _ _ k ckH1410 (by omega) (by omega)
  by_cases b1425:k<1440
  · exact extract _ _ _ k ckH1425 (by omega) (by omega)
  by_cases b1440:k<1455
  · exact extract _ _ _ k ckH1440 (by omega) (by omega)
  by_cases b1455:k<1470
  · exact extract _ _ _ k ckH1455 (by omega) (by omega)
  by_cases b1470:k<1485
  · exact extract _ _ _ k ckH1470 (by omega) (by omega)
  exact extract _ _ _ k ckH1485 (by omega) (by omega)
end A344388.FineShared
