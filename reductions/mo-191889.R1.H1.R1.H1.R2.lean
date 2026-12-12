import OMAReductions.R_mo_191889_R1_H1_R1
import Mathlib
/-! A modular-symbol route through the congruent-number curve of area 2. The character sums use a level-64 table, packed in base nine. H1 isolates the analytical nonvanishing implication. H2 asks for the 251 finite nonzero sums. Credit: @Oceanswave. -/
open private OMA.R_mo_191889_R1_H1_R1.signed_balance OMA.R_mo_191889_R1_H1_R1.mod_eight from OMAReductions.R_mo_191889_R1_H1_R1
namespace OMA.R_mo_191889_R1_H1_R1_H1_R2
def H1 : Prop := let E:=fun (c d:ℕ)=>(let j:=if d%2=1 then c*d^15%64 else 64+(d*c^15%64)/2;
      ((1243176254803498859483248481013472049486753093930040179492527202222510389387851312650624640/9^j%9:ℕ):ℤ)-4);
  let law:=fun (w:ℕ→ℕ→ℕ→ℕ→Bool→ℤ)=>∀b a l m:ℕ,∀s:Bool,w b a l m s=
    (if a=0 then 0 else let t:=(b/a*m+l)%64; E (if s then 64-m else m) t+w a (b%a) m t (!s));
  let val_:=fun (w:ℕ→ℕ→ℕ→ℕ→Bool→ℤ) (b:ℕ)=>(List.range b).foldl
    (fun (v:ℤ) (a:ℕ)=>v+jacobiSym (a:ℤ) b*(2+w b a 0 1 true)) 0;
  ∀w,law w → ∀b:ℕ,0<b → Squarefree b → b%8=1 → val_ w b≠0 →
    ¬∃a d k:ℚ,0<a ∧ 0<d ∧ 0<k ∧ a^2+d^2=k^2 ∧ a*d=4*(b:ℚ)
def H2 : Prop := let E:=fun (c d:ℕ)=>(let j:=if d%2=1 then c*d^15%64 else 64+(d*c^15%64)/2;
      ((1243176254803498859483248481013472049486753093930040179492527202222510389387851312650624640/9^j%9:ℕ):ℤ)-4);
  let law:=fun (w:ℕ→ℕ→ℕ→ℕ→Bool→ℤ)=>∀b a l m:ℕ,∀s:Bool,w b a l m s=
    (if a=0 then 0 else let t:=(b/a*m+l)%64; E (if s then 64-m else m) t+w a (b%a) m t (!s));
  let val_:=fun (w:ℕ→ℕ→ℕ→ℕ→Bool→ℤ) (b:ℕ)=>(List.range b).foldl
    (fun (v:ℤ) (a:ℕ)=>v+jacobiSym (a:ℤ) b*(2+w b a 0 1 true)) 0;
  ∃w,law w ∧ ∀ b:ℕ,b≤10000 → 1<b → Squarefree b → (∀p∈b.primeFactors,p%8=1) →
    b∉({4721,4777,6497,6577,9881}:Finset ℕ) → b∉({1513,2329,2993,4369,4633,7081,7361,7769,8633,9809}:Finset ℕ) →
    (0x59000000404400400c01c009800090a300047c00880081a224525000460400844000020c11434141120000800404110830810c0240154806000002c0201001000211104811204009101308048100411e2640002401046081080c11401810804821c1010401400f100183500844068641429102000cc012018a16020411340cc300008a204112044183002080516100001905410060062509087004:ℕ).testBit (b/8)=false → val_ w b≠0
theorem main:H1 → H2 → OMA.R_mo_191889_R1_H1_R1.H1:=by
  rintro obstruction ⟨w,law,values⟩ b lo hi sf res ne ne' tri
  have eight:=OMA.R_mo_191889_R1_H1_R1.mod_eight sf res
  have t:=OMA.R_mo_191889_R1_H1_R1.signed_balance hi eight
  apply of_decide_eq_true
  rw [←t]
  cases bit:(0x59000000404400400c01c009800090a300047c00880081a224525000460400844000020c11434141120000800404110830810c0240154806000002c0201001000211104811204009101308048100411e2640002401046081080c11401810804821c1010401400f100183500844068641429102000cc012018a16020411340cc300008a204112044183002080516100001905410060062509087004:ℕ).testBit (b/8) with
  | true=>rfl
  | false=>exact False.elim (obstruction w law b (by omega) sf eight (values b hi lo sf res ne ne' bit) tri)
end OMA.R_mo_191889_R1_H1_R1_H1_R2
