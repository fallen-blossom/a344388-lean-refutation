import FSShared
namespace A344388.FineShared
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2600
theorem ckG3600 : flags nG 3600 60=true :=by decide +kernel
theorem ckG3660 : flags nG 3660 60=true :=by decide +kernel
theorem ckG3720 : flags nG 3720 60=true :=by decide +kernel
theorem ckG3780 : flags nG 3780 60=true :=by decide +kernel
theorem ckG3840 : flags nG 3840 60=true :=by decide +kernel
theorem ckG3900 : flags nG 3900 60=true :=by decide +kernel
theorem ckG3960 : flags nG 3960 60=true :=by decide +kernel
theorem ckG4020 : flags nG 4020 60=true :=by decide +kernel
theorem ckG4080 : flags nG 4080 60=true :=by decide +kernel
theorem ckG4140 : flags nG 4140 60=true :=by decide +kernel
theorem ckG4200 : flags nG 4200 60=true :=by decide +kernel
theorem ckG4260 : flags nG 4260 60=true :=by decide +kernel
theorem ckG4320 : flags nG 4320 60=true :=by decide +kernel
theorem ckG4380 : flags nG 4380 60=true :=by decide +kernel
theorem ckG4440 : flags nG 4440 60=true :=by decide +kernel
theorem ckG4500 : flags nG 4500 60=true :=by decide +kernel
theorem ckG4560 : flags nG 4560 60=true :=by decide +kernel
theorem ckG4620 : flags nG 4620 60=true :=by decide +kernel
theorem ckG4680 : flags nG 4680 60=true :=by decide +kernel
theorem ckG4740 : flags nG 4740 60=true :=by decide +kernel
theorem bFSG3 (k:ℕ)(hk:3600≤k)(hk':k<4800):nG k=true:=by
  by_cases b3600:k<3660
  · exact extract _ _ _ k ckG3600 (by omega) (by omega)
  by_cases b3660:k<3720
  · exact extract _ _ _ k ckG3660 (by omega) (by omega)
  by_cases b3720:k<3780
  · exact extract _ _ _ k ckG3720 (by omega) (by omega)
  by_cases b3780:k<3840
  · exact extract _ _ _ k ckG3780 (by omega) (by omega)
  by_cases b3840:k<3900
  · exact extract _ _ _ k ckG3840 (by omega) (by omega)
  by_cases b3900:k<3960
  · exact extract _ _ _ k ckG3900 (by omega) (by omega)
  by_cases b3960:k<4020
  · exact extract _ _ _ k ckG3960 (by omega) (by omega)
  by_cases b4020:k<4080
  · exact extract _ _ _ k ckG4020 (by omega) (by omega)
  by_cases b4080:k<4140
  · exact extract _ _ _ k ckG4080 (by omega) (by omega)
  by_cases b4140:k<4200
  · exact extract _ _ _ k ckG4140 (by omega) (by omega)
  by_cases b4200:k<4260
  · exact extract _ _ _ k ckG4200 (by omega) (by omega)
  by_cases b4260:k<4320
  · exact extract _ _ _ k ckG4260 (by omega) (by omega)
  by_cases b4320:k<4380
  · exact extract _ _ _ k ckG4320 (by omega) (by omega)
  by_cases b4380:k<4440
  · exact extract _ _ _ k ckG4380 (by omega) (by omega)
  by_cases b4440:k<4500
  · exact extract _ _ _ k ckG4440 (by omega) (by omega)
  by_cases b4500:k<4560
  · exact extract _ _ _ k ckG4500 (by omega) (by omega)
  by_cases b4560:k<4620
  · exact extract _ _ _ k ckG4560 (by omega) (by omega)
  by_cases b4620:k<4680
  · exact extract _ _ _ k ckG4620 (by omega) (by omega)
  by_cases b4680:k<4740
  · exact extract _ _ _ k ckG4680 (by omega) (by omega)
  exact extract _ _ _ k ckG4740 (by omega) (by omega)
end A344388.FineShared
