import FXRWord
import FXCSeg
namespace A344388.FineRun
theorem joinHP (h:ℕ→Fixed.Box)(t a m n X Y:ℕ)
 (ex:rword h t a m=X)(ey:rword h t (a+m) n=Y):
 rword h t a (m+n)=X*FinalFine.D^n+Y:=by rw[rword_join,ex,ey]
theorem joinAP (q:ℕ)(c:ℕ→Column)(k r a m n X Y:ℕ)
 (ex:bitSeg q c k r a m=X)(ey:bitSeg q c k r (a+m) n=Y):
 bitSeg q c k r a (m+n)=X+(Y<<<(q*m)):=by rw[bitGlue,ex,ey]
end A344388.FineRun
