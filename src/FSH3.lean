import FSShared
namespace A344388.FineShared
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2600
theorem ckH900 : flags nH 900 15=true :=by decide +kernel
theorem ckH915 : flags nH 915 15=true :=by decide +kernel
theorem ckH930 : flags nH 930 15=true :=by decide +kernel
theorem ckH945 : flags nH 945 15=true :=by decide +kernel
theorem ckH960 : flags nH 960 15=true :=by decide +kernel
theorem ckH975 : flags nH 975 15=true :=by decide +kernel
theorem ckH990 : flags nH 990 15=true :=by decide +kernel
theorem ckH1005 : flags nH 1005 15=true :=by decide +kernel
theorem ckH1020 : flags nH 1020 15=true :=by decide +kernel
theorem ckH1035 : flags nH 1035 15=true :=by decide +kernel
theorem ckH1050 : flags nH 1050 15=true :=by decide +kernel
theorem ckH1065 : flags nH 1065 15=true :=by decide +kernel
theorem ckH1080 : flags nH 1080 15=true :=by decide +kernel
theorem ckH1095 : flags nH 1095 15=true :=by decide +kernel
theorem ckH1110 : flags nH 1110 15=true :=by decide +kernel
theorem ckH1125 : flags nH 1125 15=true :=by decide +kernel
theorem ckH1140 : flags nH 1140 15=true :=by decide +kernel
theorem ckH1155 : flags nH 1155 15=true :=by decide +kernel
theorem ckH1170 : flags nH 1170 15=true :=by decide +kernel
theorem ckH1185 : flags nH 1185 15=true :=by decide +kernel
theorem bFSH3 (k:ℕ)(hk:900≤k)(hk':k<1200):nH k=true:=by
  by_cases b900:k<915
  · exact extract _ _ _ k ckH900 (by omega) (by omega)
  by_cases b915:k<930
  · exact extract _ _ _ k ckH915 (by omega) (by omega)
  by_cases b930:k<945
  · exact extract _ _ _ k ckH930 (by omega) (by omega)
  by_cases b945:k<960
  · exact extract _ _ _ k ckH945 (by omega) (by omega)
  by_cases b960:k<975
  · exact extract _ _ _ k ckH960 (by omega) (by omega)
  by_cases b975:k<990
  · exact extract _ _ _ k ckH975 (by omega) (by omega)
  by_cases b990:k<1005
  · exact extract _ _ _ k ckH990 (by omega) (by omega)
  by_cases b1005:k<1020
  · exact extract _ _ _ k ckH1005 (by omega) (by omega)
  by_cases b1020:k<1035
  · exact extract _ _ _ k ckH1020 (by omega) (by omega)
  by_cases b1035:k<1050
  · exact extract _ _ _ k ckH1035 (by omega) (by omega)
  by_cases b1050:k<1065
  · exact extract _ _ _ k ckH1050 (by omega) (by omega)
  by_cases b1065:k<1080
  · exact extract _ _ _ k ckH1065 (by omega) (by omega)
  by_cases b1080:k<1095
  · exact extract _ _ _ k ckH1080 (by omega) (by omega)
  by_cases b1095:k<1110
  · exact extract _ _ _ k ckH1095 (by omega) (by omega)
  by_cases b1110:k<1125
  · exact extract _ _ _ k ckH1110 (by omega) (by omega)
  by_cases b1125:k<1140
  · exact extract _ _ _ k ckH1125 (by omega) (by omega)
  by_cases b1140:k<1155
  · exact extract _ _ _ k ckH1140 (by omega) (by omega)
  by_cases b1155:k<1170
  · exact extract _ _ _ k ckH1155 (by omega) (by omega)
  by_cases b1170:k<1185
  · exact extract _ _ _ k ckH1170 (by omega) (by omega)
  exact extract _ _ _ k ckH1185 (by omega) (by omega)
end A344388.FineShared
