import Mathlib

/-!
# A uniform linear bound for the movable part of the canonical system
Source: https://mathoverflow.net/questions/52799
Credit: @asternberg

For a minimal complex surface of general type with p=p_g≥2, write
v=K², m=K.M. Use BMY and Hodge index. For surface image use
d=M²≥p−2. For a pencil use d=C² and t=K.C on a moving fibre,
and parity from adjunction. The inequality below covers both,
including a pencil with base points and the small-volume edge case.
-/
namespace OMA.S_mo_52799
theorem main :
    ∀ p v m : ℤ, 2 ≤ p → 0 < v → 0 < m → v ≤ 9*(p+1) →
      ((3 ≤ p ∧ ∃ d : ℤ, p-2 ≤ d ∧ v*d ≤ m^2) ∨
       (∃ t d : ℤ, 0 < t ∧ 0 ≤ d ∧ (2:ℤ) ∣ t+d ∧ v*d ≤ t^2 ∧ (p-1)*t ≤ m)) →
      2*v ≤ 27*m ∧ (3 ≤ p → v ≤ 9*m) ∧ (3 ≤ p → v*(p-2) ≤ m^2 ∨ 2*(p-1) ≤ m ∨ v=1) := by
  sorry
end OMA.S_mo_52799
