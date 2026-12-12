import FSShared
namespace A344388.FineShared
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2600
theorem ckG0 : flags nG 0 60=true :=by decide +kernel
theorem ckG60 : flags nG 60 60=true :=by decide +kernel
theorem ckG120 : flags nG 120 60=true :=by decide +kernel
theorem ckG180 : flags nG 180 60=true :=by decide +kernel
theorem ckG240 : flags nG 240 60=true :=by decide +kernel
theorem ckG300 : flags nG 300 60=true :=by decide +kernel
theorem ckG360 : flags nG 360 60=true :=by decide +kernel
theorem ckG420 : flags nG 420 60=true :=by decide +kernel
theorem ckG480 : flags nG 480 60=true :=by decide +kernel
theorem ckG540 : flags nG 540 60=true :=by decide +kernel
theorem ckG600 : flags nG 600 60=true :=by decide +kernel
theorem ckG660 : flags nG 660 60=true :=by decide +kernel
theorem ckG720 : flags nG 720 60=true :=by decide +kernel
theorem ckG780 : flags nG 780 60=true :=by decide +kernel
theorem ckG840 : flags nG 840 60=true :=by decide +kernel
theorem ckG900 : flags nG 900 60=true :=by decide +kernel
theorem ckG960 : flags nG 960 60=true :=by decide +kernel
theorem ckG1020 : flags nG 1020 60=true :=by decide +kernel
theorem ckG1080 : flags nG 1080 60=true :=by decide +kernel
theorem ckG1140 : flags nG 1140 60=true :=by decide +kernel
theorem bFSG0 (k:ℕ)(hk:0≤k)(hk':k<1200):nG k=true:=by
  by_cases b0:k<60
  · exact extract _ _ _ k ckG0 (by omega) (by omega)
  by_cases b60:k<120
  · exact extract _ _ _ k ckG60 (by omega) (by omega)
  by_cases b120:k<180
  · exact extract _ _ _ k ckG120 (by omega) (by omega)
  by_cases b180:k<240
  · exact extract _ _ _ k ckG180 (by omega) (by omega)
  by_cases b240:k<300
  · exact extract _ _ _ k ckG240 (by omega) (by omega)
  by_cases b300:k<360
  · exact extract _ _ _ k ckG300 (by omega) (by omega)
  by_cases b360:k<420
  · exact extract _ _ _ k ckG360 (by omega) (by omega)
  by_cases b420:k<480
  · exact extract _ _ _ k ckG420 (by omega) (by omega)
  by_cases b480:k<540
  · exact extract _ _ _ k ckG480 (by omega) (by omega)
  by_cases b540:k<600
  · exact extract _ _ _ k ckG540 (by omega) (by omega)
  by_cases b600:k<660
  · exact extract _ _ _ k ckG600 (by omega) (by omega)
  by_cases b660:k<720
  · exact extract _ _ _ k ckG660 (by omega) (by omega)
  by_cases b720:k<780
  · exact extract _ _ _ k ckG720 (by omega) (by omega)
  by_cases b780:k<840
  · exact extract _ _ _ k ckG780 (by omega) (by omega)
  by_cases b840:k<900
  · exact extract _ _ _ k ckG840 (by omega) (by omega)
  by_cases b900:k<960
  · exact extract _ _ _ k ckG900 (by omega) (by omega)
  by_cases b960:k<1020
  · exact extract _ _ _ k ckG960 (by omega) (by omega)
  by_cases b1020:k<1080
  · exact extract _ _ _ k ckG1020 (by omega) (by omega)
  by_cases b1080:k<1140
  · exact extract _ _ _ k ckG1080 (by omega) (by omega)
  exact extract _ _ _ k ckG1140 (by omega) (by omega)
end A344388.FineShared
