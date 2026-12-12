import FSShared
namespace A344388.FineShared
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2600
theorem ckG2400 : flags nG 2400 60=true :=by decide +kernel
theorem ckG2460 : flags nG 2460 60=true :=by decide +kernel
theorem ckG2520 : flags nG 2520 60=true :=by decide +kernel
theorem ckG2580 : flags nG 2580 60=true :=by decide +kernel
theorem ckG2640 : flags nG 2640 60=true :=by decide +kernel
theorem ckG2700 : flags nG 2700 60=true :=by decide +kernel
theorem ckG2760 : flags nG 2760 60=true :=by decide +kernel
theorem ckG2820 : flags nG 2820 60=true :=by decide +kernel
theorem ckG2880 : flags nG 2880 60=true :=by decide +kernel
theorem ckG2940 : flags nG 2940 60=true :=by decide +kernel
theorem ckG3000 : flags nG 3000 60=true :=by decide +kernel
theorem ckG3060 : flags nG 3060 60=true :=by decide +kernel
theorem ckG3120 : flags nG 3120 60=true :=by decide +kernel
theorem ckG3180 : flags nG 3180 60=true :=by decide +kernel
theorem ckG3240 : flags nG 3240 60=true :=by decide +kernel
theorem ckG3300 : flags nG 3300 60=true :=by decide +kernel
theorem ckG3360 : flags nG 3360 60=true :=by decide +kernel
theorem ckG3420 : flags nG 3420 60=true :=by decide +kernel
theorem ckG3480 : flags nG 3480 60=true :=by decide +kernel
theorem ckG3540 : flags nG 3540 60=true :=by decide +kernel
theorem bFSG2 (k:ℕ)(hk:2400≤k)(hk':k<3600):nG k=true:=by
  by_cases b2400:k<2460
  · exact extract _ _ _ k ckG2400 (by omega) (by omega)
  by_cases b2460:k<2520
  · exact extract _ _ _ k ckG2460 (by omega) (by omega)
  by_cases b2520:k<2580
  · exact extract _ _ _ k ckG2520 (by omega) (by omega)
  by_cases b2580:k<2640
  · exact extract _ _ _ k ckG2580 (by omega) (by omega)
  by_cases b2640:k<2700
  · exact extract _ _ _ k ckG2640 (by omega) (by omega)
  by_cases b2700:k<2760
  · exact extract _ _ _ k ckG2700 (by omega) (by omega)
  by_cases b2760:k<2820
  · exact extract _ _ _ k ckG2760 (by omega) (by omega)
  by_cases b2820:k<2880
  · exact extract _ _ _ k ckG2820 (by omega) (by omega)
  by_cases b2880:k<2940
  · exact extract _ _ _ k ckG2880 (by omega) (by omega)
  by_cases b2940:k<3000
  · exact extract _ _ _ k ckG2940 (by omega) (by omega)
  by_cases b3000:k<3060
  · exact extract _ _ _ k ckG3000 (by omega) (by omega)
  by_cases b3060:k<3120
  · exact extract _ _ _ k ckG3060 (by omega) (by omega)
  by_cases b3120:k<3180
  · exact extract _ _ _ k ckG3120 (by omega) (by omega)
  by_cases b3180:k<3240
  · exact extract _ _ _ k ckG3180 (by omega) (by omega)
  by_cases b3240:k<3300
  · exact extract _ _ _ k ckG3240 (by omega) (by omega)
  by_cases b3300:k<3360
  · exact extract _ _ _ k ckG3300 (by omega) (by omega)
  by_cases b3360:k<3420
  · exact extract _ _ _ k ckG3360 (by omega) (by omega)
  by_cases b3420:k<3480
  · exact extract _ _ _ k ckG3420 (by omega) (by omega)
  by_cases b3480:k<3540
  · exact extract _ _ _ k ckG3480 (by omega) (by omega)
  exact extract _ _ _ k ckG3540 (by omega) (by omega)
end A344388.FineShared
