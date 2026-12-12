import N75Data
import NProd0
import NProd1
import NProd2
import NProd3
import NProd4
import NProd5
import NProd6
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace A344388.Cohort75.Num
open A344388.EndToEnd A344388.PackedTaylor A344388.Cohort75
def front :=h0++h15++h30++h45++h60
def hflo := pkN ((front.map (fun x=>x.l.toNat)).reverse.toArray)
def hfhi := pkN ((front.map (fun x=>x.h.toNat)).reverse.toArray)
def hlo:Nat:=(h0pl >>> 137424)+(hflo <<< 217056)
def hhi:Nat:=(h0ph >>> 137424)+(hfhi <<< 217056)
def loc (a h start:Nat):Nat:=((a*h) >>> (168*(1292+start)))%(2^(168*15))
def c0 (i:Nat):Shared.Chan := ⟨loc a0pl hlo i,loc a0ph hhi i,loc a0ml hlo i,loc a0mh hhi i,147573952589676384976,147573952589676386282⟩
def c1 (i:Nat):Shared.Chan := ⟨loc a1pl hlo i,loc a1ph hhi i,loc a1ml hlo i,loc a1mh hhi i,56097132806591091,56097132806592385⟩
def c2 (i:Nat):Shared.Chan := ⟨loc a2pl hlo i,loc a2ph hhi i,loc a2ml hlo i,loc a2mh hhi i,63972433899558,63972433900851⟩
def c3 (i:Nat):Shared.Chan := ⟨loc a3pl hlo i,loc a3ph hhi i,loc a3ml hlo i,loc a3mh hhi i,121588873059,121588874352⟩
def c4 (i:Nat):Shared.Chan := ⟨loc a4pl hlo i,loc a4ph hhi i,loc a4ml hlo i,loc a4mh hhi i,323536090,323537383⟩
def c5 (i:Nat):Shared.Chan := ⟨loc a5pl hlo i,loc a5ph hhi i,loc a5ml hlo i,loc a5mh hhi i,1106812,1108105⟩
def c6 (i:Nat):Shared.Chan := ⟨loc a6pl hlo i,loc a6ph hhi i,loc a6ml hlo i,loc a6mh hhi i,4589,5882⟩
def cc (i:Nat):List Shared.Chan:=[c0 i,c1 i,c2 i,c3 i,c4 i,c5 i,c6 i]
theorem gate0:Shared.batchPass (cc 0) r0 (-752)=true:=by decide +kernel
theorem gate15:Shared.batchPass (cc 15) r15 (-692)=true:=by decide +kernel
theorem gate30:Shared.batchPass (cc 30) r30 (-632)=true:=by decide +kernel
theorem gate45:Shared.batchPass (cc 45) r45 (-572)=true:=by decide +kernel
theorem gate60:Shared.batchPass (cc 60) r60 (-512)=true:=by decide +kernel
#print axioms gate60
end A344388.Cohort75.Num
