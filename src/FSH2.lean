import FSShared
namespace A344388.FineShared
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2600
theorem ckH600 : flags nH 600 15=true :=by decide +kernel
theorem ckH615 : flags nH 615 15=true :=by decide +kernel
theorem ckH630 : flags nH 630 15=true :=by decide +kernel
theorem ckH645 : flags nH 645 15=true :=by decide +kernel
theorem ckH660 : flags nH 660 15=true :=by decide +kernel
theorem ckH675 : flags nH 675 15=true :=by decide +kernel
theorem ckH690 : flags nH 690 15=true :=by decide +kernel
theorem ckH705 : flags nH 705 15=true :=by decide +kernel
theorem ckH720 : flags nH 720 15=true :=by decide +kernel
theorem ckH735 : flags nH 735 15=true :=by decide +kernel
theorem ckH750 : flags nH 750 15=true :=by decide +kernel
theorem ckH765 : flags nH 765 15=true :=by decide +kernel
theorem ckH780 : flags nH 780 15=true :=by decide +kernel
theorem ckH795 : flags nH 795 15=true :=by decide +kernel
theorem ckH810 : flags nH 810 15=true :=by decide +kernel
theorem ckH825 : flags nH 825 15=true :=by decide +kernel
theorem ckH840 : flags nH 840 15=true :=by decide +kernel
theorem ckH855 : flags nH 855 15=true :=by decide +kernel
theorem ckH870 : flags nH 870 15=true :=by decide +kernel
theorem ckH885 : flags nH 885 15=true :=by decide +kernel
theorem bFSH2 (k:ℕ)(hk:600≤k)(hk':k<900):nH k=true:=by
  by_cases b600:k<615
  · exact extract _ _ _ k ckH600 (by omega) (by omega)
  by_cases b615:k<630
  · exact extract _ _ _ k ckH615 (by omega) (by omega)
  by_cases b630:k<645
  · exact extract _ _ _ k ckH630 (by omega) (by omega)
  by_cases b645:k<660
  · exact extract _ _ _ k ckH645 (by omega) (by omega)
  by_cases b660:k<675
  · exact extract _ _ _ k ckH660 (by omega) (by omega)
  by_cases b675:k<690
  · exact extract _ _ _ k ckH675 (by omega) (by omega)
  by_cases b690:k<705
  · exact extract _ _ _ k ckH690 (by omega) (by omega)
  by_cases b705:k<720
  · exact extract _ _ _ k ckH705 (by omega) (by omega)
  by_cases b720:k<735
  · exact extract _ _ _ k ckH720 (by omega) (by omega)
  by_cases b735:k<750
  · exact extract _ _ _ k ckH735 (by omega) (by omega)
  by_cases b750:k<765
  · exact extract _ _ _ k ckH750 (by omega) (by omega)
  by_cases b765:k<780
  · exact extract _ _ _ k ckH765 (by omega) (by omega)
  by_cases b780:k<795
  · exact extract _ _ _ k ckH780 (by omega) (by omega)
  by_cases b795:k<810
  · exact extract _ _ _ k ckH795 (by omega) (by omega)
  by_cases b810:k<825
  · exact extract _ _ _ k ckH810 (by omega) (by omega)
  by_cases b825:k<840
  · exact extract _ _ _ k ckH825 (by omega) (by omega)
  by_cases b840:k<855
  · exact extract _ _ _ k ckH840 (by omega) (by omega)
  by_cases b855:k<870
  · exact extract _ _ _ k ckH855 (by omega) (by omega)
  by_cases b870:k<885
  · exact extract _ _ _ k ckH870 (by omega) (by omega)
  exact extract _ _ _ k ckH885 (by omega) (by omega)
end A344388.FineShared
