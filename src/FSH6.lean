import FSShared
namespace A344388.FineShared
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2600
theorem ckH1800 : flags nH 1800 15=true :=by decide +kernel
theorem ckH1815 : flags nH 1815 15=true :=by decide +kernel
theorem ckH1830 : flags nH 1830 15=true :=by decide +kernel
theorem ckH1845 : flags nH 1845 15=true :=by decide +kernel
theorem ckH1860 : flags nH 1860 15=true :=by decide +kernel
theorem ckH1875 : flags nH 1875 15=true :=by decide +kernel
theorem ckH1890 : flags nH 1890 15=true :=by decide +kernel
theorem ckH1905 : flags nH 1905 15=true :=by decide +kernel
theorem ckH1920 : flags nH 1920 15=true :=by decide +kernel
theorem ckH1935 : flags nH 1935 15=true :=by decide +kernel
theorem ckH1950 : flags nH 1950 15=true :=by decide +kernel
theorem ckH1965 : flags nH 1965 15=true :=by decide +kernel
theorem ckH1980 : flags nH 1980 15=true :=by decide +kernel
theorem ckH1995 : flags nH 1995 15=true :=by decide +kernel
theorem ckH2010 : flags nH 2010 15=true :=by decide +kernel
theorem ckH2025 : flags nH 2025 15=true :=by decide +kernel
theorem ckH2040 : flags nH 2040 15=true :=by decide +kernel
theorem ckH2055 : flags nH 2055 15=true :=by decide +kernel
theorem ckH2070 : flags nH 2070 15=true :=by decide +kernel
theorem ckH2085 : flags nH 2085 15=true :=by decide +kernel
theorem bFSH6 (k:ℕ)(hk:1800≤k)(hk':k<2100):nH k=true:=by
  by_cases b1800:k<1815
  · exact extract _ _ _ k ckH1800 (by omega) (by omega)
  by_cases b1815:k<1830
  · exact extract _ _ _ k ckH1815 (by omega) (by omega)
  by_cases b1830:k<1845
  · exact extract _ _ _ k ckH1830 (by omega) (by omega)
  by_cases b1845:k<1860
  · exact extract _ _ _ k ckH1845 (by omega) (by omega)
  by_cases b1860:k<1875
  · exact extract _ _ _ k ckH1860 (by omega) (by omega)
  by_cases b1875:k<1890
  · exact extract _ _ _ k ckH1875 (by omega) (by omega)
  by_cases b1890:k<1905
  · exact extract _ _ _ k ckH1890 (by omega) (by omega)
  by_cases b1905:k<1920
  · exact extract _ _ _ k ckH1905 (by omega) (by omega)
  by_cases b1920:k<1935
  · exact extract _ _ _ k ckH1920 (by omega) (by omega)
  by_cases b1935:k<1950
  · exact extract _ _ _ k ckH1935 (by omega) (by omega)
  by_cases b1950:k<1965
  · exact extract _ _ _ k ckH1950 (by omega) (by omega)
  by_cases b1965:k<1980
  · exact extract _ _ _ k ckH1965 (by omega) (by omega)
  by_cases b1980:k<1995
  · exact extract _ _ _ k ckH1980 (by omega) (by omega)
  by_cases b1995:k<2010
  · exact extract _ _ _ k ckH1995 (by omega) (by omega)
  by_cases b2010:k<2025
  · exact extract _ _ _ k ckH2010 (by omega) (by omega)
  by_cases b2025:k<2040
  · exact extract _ _ _ k ckH2025 (by omega) (by omega)
  by_cases b2040:k<2055
  · exact extract _ _ _ k ckH2040 (by omega) (by omega)
  by_cases b2055:k<2070
  · exact extract _ _ _ k ckH2055 (by omega) (by omega)
  by_cases b2070:k<2085
  · exact extract _ _ _ k ckH2070 (by omega) (by omega)
  exact extract _ _ _ k ckH2085 (by omega) (by omega)
end A344388.FineShared
