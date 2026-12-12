import FGSl0
import FGSl1
import FGSl2
import FGSl3
import FGSl4
import FGSl5
import FGSl6
namespace A344388.FineRun
theorem extract (a n k:ℕ)(h:flags a n=true)(h0:a≤k)(h1:k<a+n):flag k=true:=by
  have t:k-a<n:=by omega
  have e:=(List.all_eq_true.mp h) (k-a) (List.mem_range.mpr t)
  change flag (a+(k-a))=true at e
  rwa [show a+(k-a)=k by omega] at e
theorem allflags (k:ℕ)(hk:k<335):flag k=true:=by
  by_cases b0:k<10
  · exact extract _ _ k ck0 (by omega) (by omega)
  by_cases b1:k<20
  · exact extract _ _ k ck10 (by omega) (by omega)
  by_cases b2:k<30
  · exact extract _ _ k ck20 (by omega) (by omega)
  by_cases b3:k<40
  · exact extract _ _ k ck30 (by omega) (by omega)
  by_cases b4:k<50
  · exact extract _ _ k ck40 (by omega) (by omega)
  by_cases b5:k<60
  · exact extract _ _ k ck50 (by omega) (by omega)
  by_cases b6:k<70
  · exact extract _ _ k ck60 (by omega) (by omega)
  by_cases b7:k<80
  · exact extract _ _ k ck70 (by omega) (by omega)
  by_cases b8:k<90
  · exact extract _ _ k ck80 (by omega) (by omega)
  by_cases b9:k<100
  · exact extract _ _ k ck90 (by omega) (by omega)
  by_cases b10:k<110
  · exact extract _ _ k ck100 (by omega) (by omega)
  by_cases b11:k<120
  · exact extract _ _ k ck110 (by omega) (by omega)
  by_cases b12:k<130
  · exact extract _ _ k ck120 (by omega) (by omega)
  by_cases b13:k<140
  · exact extract _ _ k ck130 (by omega) (by omega)
  by_cases b14:k<150
  · exact extract _ _ k ck140 (by omega) (by omega)
  by_cases b15:k<160
  · exact extract _ _ k ck150 (by omega) (by omega)
  by_cases b16:k<170
  · exact extract _ _ k ck160 (by omega) (by omega)
  by_cases b17:k<180
  · exact extract _ _ k ck170 (by omega) (by omega)
  by_cases b18:k<190
  · exact extract _ _ k ck180 (by omega) (by omega)
  by_cases b19:k<200
  · exact extract _ _ k ck190 (by omega) (by omega)
  by_cases b20:k<210
  · exact extract _ _ k ck200 (by omega) (by omega)
  by_cases b21:k<220
  · exact extract _ _ k ck210 (by omega) (by omega)
  by_cases b22:k<230
  · exact extract _ _ k ck220 (by omega) (by omega)
  by_cases b23:k<240
  · exact extract _ _ k ck230 (by omega) (by omega)
  by_cases b24:k<250
  · exact extract _ _ k ck240 (by omega) (by omega)
  by_cases b25:k<260
  · exact extract _ _ k ck250 (by omega) (by omega)
  by_cases b26:k<270
  · exact extract _ _ k ck260 (by omega) (by omega)
  by_cases b27:k<280
  · exact extract _ _ k ck270 (by omega) (by omega)
  by_cases b28:k<290
  · exact extract _ _ k ck280 (by omega) (by omega)
  by_cases b29:k<300
  · exact extract _ _ k ck290 (by omega) (by omega)
  by_cases b30:k<310
  · exact extract _ _ k ck300 (by omega) (by omega)
  by_cases b31:k<320
  · exact extract _ _ k ck310 (by omega) (by omega)
  by_cases b32:k<330
  · exact extract _ _ k ck320 (by omega) (by omega)
  exact extract _ _ k ck330 (by omega) (by omega)
#print axioms allflags
end A344388.FineRun
