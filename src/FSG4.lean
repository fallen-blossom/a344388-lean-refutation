import FSShared
namespace A344388.FineShared
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2600
theorem ckG4800 : flags nG 4800 60=true :=by decide +kernel
theorem ckG4860 : flags nG 4860 60=true :=by decide +kernel
theorem ckG4920 : flags nG 4920 60=true :=by decide +kernel
theorem ckG4980 : flags nG 4980 60=true :=by decide +kernel
theorem ckG5040 : flags nG 5040 45=true :=by decide +kernel
theorem bFSG4 (k:ℕ)(hk:4800≤k)(hk':k<5085):nG k=true:=by
  by_cases b4800:k<4860
  · exact extract _ _ _ k ckG4800 (by omega) (by omega)
  by_cases b4860:k<4920
  · exact extract _ _ _ k ckG4860 (by omega) (by omega)
  by_cases b4920:k<4980
  · exact extract _ _ _ k ckG4920 (by omega) (by omega)
  by_cases b4980:k<5040
  · exact extract _ _ _ k ckG4980 (by omega) (by omega)
  exact extract _ _ _ k ckG5040 (by omega) (by omega)
end A344388.FineShared
