import FSShared
namespace A344388.FineShared
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2600
theorem ckH0 : flags nH 0 15=true :=by decide +kernel
theorem ckH15 : flags nH 15 15=true :=by decide +kernel
theorem ckH30 : flags nH 30 15=true :=by decide +kernel
theorem ckH45 : flags nH 45 15=true :=by decide +kernel
theorem ckH60 : flags nH 60 15=true :=by decide +kernel
theorem ckH75 : flags nH 75 15=true :=by decide +kernel
theorem ckH90 : flags nH 90 15=true :=by decide +kernel
theorem ckH105 : flags nH 105 15=true :=by decide +kernel
theorem ckH120 : flags nH 120 15=true :=by decide +kernel
theorem ckH135 : flags nH 135 15=true :=by decide +kernel
theorem ckH150 : flags nH 150 15=true :=by decide +kernel
theorem ckH165 : flags nH 165 15=true :=by decide +kernel
theorem ckH180 : flags nH 180 15=true :=by decide +kernel
theorem ckH195 : flags nH 195 15=true :=by decide +kernel
theorem ckH210 : flags nH 210 15=true :=by decide +kernel
theorem ckH225 : flags nH 225 15=true :=by decide +kernel
theorem ckH240 : flags nH 240 15=true :=by decide +kernel
theorem ckH255 : flags nH 255 15=true :=by decide +kernel
theorem ckH270 : flags nH 270 15=true :=by decide +kernel
theorem ckH285 : flags nH 285 15=true :=by decide +kernel
theorem bFSH0 (k:ℕ)(hk:0≤k)(hk':k<300):nH k=true:=by
  by_cases b0:k<15
  · exact extract _ _ _ k ckH0 (by omega) (by omega)
  by_cases b15:k<30
  · exact extract _ _ _ k ckH15 (by omega) (by omega)
  by_cases b30:k<45
  · exact extract _ _ _ k ckH30 (by omega) (by omega)
  by_cases b45:k<60
  · exact extract _ _ _ k ckH45 (by omega) (by omega)
  by_cases b60:k<75
  · exact extract _ _ _ k ckH60 (by omega) (by omega)
  by_cases b75:k<90
  · exact extract _ _ _ k ckH75 (by omega) (by omega)
  by_cases b90:k<105
  · exact extract _ _ _ k ckH90 (by omega) (by omega)
  by_cases b105:k<120
  · exact extract _ _ _ k ckH105 (by omega) (by omega)
  by_cases b120:k<135
  · exact extract _ _ _ k ckH120 (by omega) (by omega)
  by_cases b135:k<150
  · exact extract _ _ _ k ckH135 (by omega) (by omega)
  by_cases b150:k<165
  · exact extract _ _ _ k ckH150 (by omega) (by omega)
  by_cases b165:k<180
  · exact extract _ _ _ k ckH165 (by omega) (by omega)
  by_cases b180:k<195
  · exact extract _ _ _ k ckH180 (by omega) (by omega)
  by_cases b195:k<210
  · exact extract _ _ _ k ckH195 (by omega) (by omega)
  by_cases b210:k<225
  · exact extract _ _ _ k ckH210 (by omega) (by omega)
  by_cases b225:k<240
  · exact extract _ _ _ k ckH225 (by omega) (by omega)
  by_cases b240:k<255
  · exact extract _ _ _ k ckH240 (by omega) (by omega)
  by_cases b255:k<270
  · exact extract _ _ _ k ckH255 (by omega) (by omega)
  by_cases b270:k<285
  · exact extract _ _ _ k ckH270 (by omega) (by omega)
  exact extract _ _ _ k ckH285 (by omega) (by omega)
end A344388.FineShared
