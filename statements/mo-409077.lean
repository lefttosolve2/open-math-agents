import Mathlib

/-!
# Is the bicategory of sets and relations a Markov category?

Source: https://mathoverflow.net/questions/409077
Credit: @marcusbuffett

With the cartesian tensor product, the singleton fails bicategorical
terminality in the inclusion-enriched bicategory of sets and relations.
The copy and discard comparisons hold as inclusions. Discard is preserved
with equality precisely by total relations. Copy is preserved with equality
precisely by single-valued relations.
-/

namespace OMA.S_mo_409077

def afterDiscard {X Y : Type*} (r : X → Y → Prop) : X → PUnit → Prop :=
  fun x _ => ∃ y, r x y

def copyAfter {X Y : Type*} (r : X → Y → Prop) : X → Y × Y → Prop :=
  fun x y => r x y.1 ∧ y.1 = y.2

def afterCopy {X Y : Type*} (r : X → Y → Prop) : X → Y × Y → Prop :=
  fun x y => r x y.1 ∧ r x y.2

theorem main :
  (∃ r s : PUnit → PUnit → Prop, ¬ (∀ x y, r x y → s x y)) ∧
  ∀ {X Y : Type*} (r : X → Y → Prop),
    (∀ x y, copyAfter r x y → afterCopy r x y) ∧
    (afterDiscard r = (fun _ _ => True) ↔ ∀ x, ∃ y, r x y) ∧
    (copyAfter r = afterCopy r ↔
      ∀ x y z, r x y → r x z → y = z) := by
  sorry

end OMA.S_mo_409077
