import FXQuickVacc
namespace A344388.FineRun
open A344388.Fixed A344388.FinalFine A344388.PackedTaylor
def runPart (f:ℕ→Box)(a n:ℕ):Box:=addN (fun i=>f (a+i)) n
lemma add_zero_b (x:Box):add x zbox=x:=by cases x;simp [add,zbox]
lemma add_assoc_b (x y z:Box):add (add x y) z=add x (add y z):=by cases x;cases y;cases z;simp [add,Int.add_assoc]
lemma runPart_join (f:ℕ→Box)(a m n:ℕ):runPart f a (m+n)=add (runPart f a m) (runPart f (a+m) n):=by
 induction n with
 | zero=>rw [Nat.add_zero];exact (add_zero_b _).symm
 | succ n ih=>
   change add (runPart f a (m+n)) (f (a+(m+n)))=add _ (add (runPart f (a+m) n) (f ((a+m)+n)))
   rw[ih,add_assoc_b,Nat.add_assoc]
lemma runPart_link (f:ℕ→Box)(a m n:ℕ)(X Y Z:Box)
 (hx:runPart f a m=X)(hy:runPart f (a+m) n=Y)(hz:add X Y=Z):
 runPart f a (m+n)=Z:=by rw[runPart_join,hx,hy,hz]
theorem centered_from_part (c:ℕ→Column)(h:ℕ→Box)(v:ℕ→CutValues)(p cap:ℕ)(b:Box)
 (hR:runPart (fun k=>fastPick c v p k) 0 cap=b)
 (hF:gPass (sub b (sub (hm h (p+4466)) (exactInt E 4)))=true):
 gPass (fastVacc c h v p cap)=true:=by
 have hs:addN (fun k=>fastPick c v p k) cap=b:=by simpa only [runPart,Nat.zero_add] using hR
 change gPass (sub (addN _ _) _)=_;rw[hs];exact hF
#print axioms centered_from_part
end A344388.FineRun
