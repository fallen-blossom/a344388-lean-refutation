import Analytic818
namespace A344388.QStrip
open A344388.High
def hval (X:ℂ):List ℚ→ℂ
 | []=>0
 | a::as=>(a:ℂ)+X*hval X as
def hadd:List ℚ→List ℚ→List ℚ
 | [],B=>B
 | A,[]=>A
 | a::as,b::bs=>(a+b)::hadd as bs
def scale (a:ℚ)(A:List ℚ):List ℚ:=A.map (a*·)
theorem h_add (X:ℂ)(A B:List ℚ):hval X (hadd A B)=hval X A+hval X B:=by
 induction A generalizing B with
 | nil=>simp [hadd,hval]
 | cons a as ih=>
   cases B with
   | nil=>simp [hadd,hval]
   | cons b bs=>simp only[hadd,hval,Rat.cast_add,ih];ring
theorem h_scale (X:ℂ)(a:ℚ)(A:List ℚ):hval X (scale a A)=(a:ℂ)*hval X A:=by
 induction A with
 | nil=>simp [scale,hval]
 | cons b bs ih=>
   change ↑(a*b)+X*hval X (scale a bs)=a*((b:ℂ)+X*hval X bs)
   rw[Rat.cast_mul,ih];ring
def shiftMul (q:ℚ)(A:List ℚ):List ℚ:=hadd (scale q A) (0::A)
theorem h_shiftMul (X:ℂ)(q:ℚ)(A:List ℚ):hval X (shiftMul q A)=(X+q)*hval X A:=by
 rw[shiftMul,h_add,h_scale,hval];push_cast;ring
def shifted (q:ℚ):List ℤ→List ℚ×List ℚ
 | []=>([],[])
 | k::ks=>let (a,b):=shifted q ks
          (hadd [((k:ℚ)/10^16)] (hadd (scale 2 (shiftMul q a)) (scale (-1) b)), a)
theorem h_shift_cl (X:ℂ)(q:ℚ)(ks:List ℤ):
 hval X (shifted q ks).1=(cl (X+q) ks).1 ∧ hval X (shifted q ks).2=(cl (X+q) ks).2:=by
 induction ks with
 | nil=>exact ⟨rfl,rfl⟩
 | cons k ks ih=>
   rcases g:shifted q ks with ⟨a,b⟩
   rcases f:cl (X+q) ks with ⟨A,B⟩
   rw[g,f] at ih
   simp only[shifted,g,cl,f,Prod.fst,Prod.snd,h_add,h_scale,h_shiftMul,hval]
   push_cast
   obtain ⟨ea,eb⟩:=ih
   change hval X a=A at ea;change hval X b=B at eb
   rw[ea,eb];constructor <;> ring
def fingerprint(q:ℚ)(ks:List ℤ):List ℚ:=
 let a:=shifted q ks
 hadd (shiftMul q a.1) (scale (-1) a.2)
theorem h_fingerprint (X:ℂ)(q:ℚ)(ks:List ℤ):hval X (fingerprint q ks)=poly (X+q) ks:=by
 change hval X (hadd _ _) = _
 rw[h_add,h_shiftMul,h_scale,(h_shift_cl X q ks).1,(h_shift_cl X q ks).2]
 unfold poly;push_cast;ring
def bound (r:ℚ):List ℚ→ℚ
 | []=>0
 | a::as=>|a|+r*bound r as
theorem bound_nonneg (r:ℚ)(hr:0≤r)(A:List ℚ):0≤bound r A:=by
 induction A with
 | nil=>rfl
 | cons a as ih=>exact add_nonneg (abs_nonneg a) (mul_nonneg hr ih)
theorem hv_bound (X:ℂ)(r:ℚ)(hr:0≤r)(hX:‖X‖≤r)(A:List ℚ):‖hval X A‖≤(bound r A:ℝ):=by
 induction A with
 | nil=>simp [hval,bound]
 | cons a as ih=>
   rw[hval,bound,Rat.cast_add,Rat.cast_mul,Rat.cast_abs]
   calc
    _≤‖(a:ℂ)‖+‖X*hval X as‖:=norm_add_le _ _
    _= |(a:ℝ)|+‖X‖*‖hval X as‖:=by simp [Complex.norm_ratCast]
    _≤_:=add_le_add_right (mul_le_mul hX ih (norm_nonneg _) (by exact_mod_cast hr)) _
theorem strip_at {z:ℂ}(q r b:ℚ)(hr:0≤r)(hz:‖z-q‖≤r)
 (h:bound r (fingerprint q coeffs)≤b):‖poly z coeffs‖≤(b:ℝ):=by
 have eq:=h_fingerprint (z-q) q coeffs
 rw[sub_add_cancel] at eq
 rw[←eq]
 exact (hv_bound _ r hr hz _).trans (by exact_mod_cast h)
#print axioms strip_at
end A344388.QStrip
