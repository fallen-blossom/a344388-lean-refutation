import FSShared
namespace A344388.FineShared
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2600
theorem ckG1200 : flags nG 1200 60=true :=by decide +kernel
theorem ckG1260 : flags nG 1260 60=true :=by decide +kernel
theorem ckG1320 : flags nG 1320 60=true :=by decide +kernel
theorem ckG1380 : flags nG 1380 60=true :=by decide +kernel
theorem ckG1440 : flags nG 1440 60=true :=by decide +kernel
theorem ckG1500 : flags nG 1500 60=true :=by decide +kernel
theorem ckG1560 : flags nG 1560 60=true :=by decide +kernel
theorem ckG1620 : flags nG 1620 60=true :=by decide +kernel
theorem ckG1680 : flags nG 1680 60=true :=by decide +kernel
theorem ckG1740 : flags nG 1740 60=true :=by decide +kernel
theorem ckG1800 : flags nG 1800 60=true :=by decide +kernel
theorem ckG1860 : flags nG 1860 60=true :=by decide +kernel
theorem ckG1920 : flags nG 1920 60=true :=by decide +kernel
theorem ckG1980 : flags nG 1980 60=true :=by decide +kernel
theorem ckG2040 : flags nG 2040 60=true :=by decide +kernel
theorem ckG2100 : flags nG 2100 60=true :=by decide +kernel
theorem ckG2160 : flags nG 2160 60=true :=by decide +kernel
theorem ckG2220 : flags nG 2220 60=true :=by decide +kernel
theorem ckG2280 : flags nG 2280 60=true :=by decide +kernel
theorem ckG2340 : flags nG 2340 60=true :=by decide +kernel
theorem bFSG1 (k:ℕ)(hk:1200≤k)(hk':k<2400):nG k=true:=by
  by_cases b1200:k<1260
  · exact extract _ _ _ k ckG1200 (by omega) (by omega)
  by_cases b1260:k<1320
  · exact extract _ _ _ k ckG1260 (by omega) (by omega)
  by_cases b1320:k<1380
  · exact extract _ _ _ k ckG1320 (by omega) (by omega)
  by_cases b1380:k<1440
  · exact extract _ _ _ k ckG1380 (by omega) (by omega)
  by_cases b1440:k<1500
  · exact extract _ _ _ k ckG1440 (by omega) (by omega)
  by_cases b1500:k<1560
  · exact extract _ _ _ k ckG1500 (by omega) (by omega)
  by_cases b1560:k<1620
  · exact extract _ _ _ k ckG1560 (by omega) (by omega)
  by_cases b1620:k<1680
  · exact extract _ _ _ k ckG1620 (by omega) (by omega)
  by_cases b1680:k<1740
  · exact extract _ _ _ k ckG1680 (by omega) (by omega)
  by_cases b1740:k<1800
  · exact extract _ _ _ k ckG1740 (by omega) (by omega)
  by_cases b1800:k<1860
  · exact extract _ _ _ k ckG1800 (by omega) (by omega)
  by_cases b1860:k<1920
  · exact extract _ _ _ k ckG1860 (by omega) (by omega)
  by_cases b1920:k<1980
  · exact extract _ _ _ k ckG1920 (by omega) (by omega)
  by_cases b1980:k<2040
  · exact extract _ _ _ k ckG1980 (by omega) (by omega)
  by_cases b2040:k<2100
  · exact extract _ _ _ k ckG2040 (by omega) (by omega)
  by_cases b2100:k<2160
  · exact extract _ _ _ k ckG2100 (by omega) (by omega)
  by_cases b2160:k<2220
  · exact extract _ _ _ k ckG2160 (by omega) (by omega)
  by_cases b2220:k<2280
  · exact extract _ _ _ k ckG2220 (by omega) (by omega)
  by_cases b2280:k<2340
  · exact extract _ _ _ k ckG2280 (by omega) (by omega)
  exact extract _ _ _ k ckG2340 (by omega) (by omega)
end A344388.FineShared
