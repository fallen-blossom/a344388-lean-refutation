import FXQStrip
namespace A344388.QStrip
open A344388.High
set_option maxHeartbeats 0
set_option maxRecDepth 25000
theorem data4b1 : bound (3/10) (fingerprint ((-1:ℚ)/4) coeffs)≤1/2:=by decide +kernel
#print axioms data4b1
end A344388.QStrip
