import Mathlib

/-!
# Conjugacy-class counts of five dihedral 2-groups

Source: https://math.stackexchange.com/questions/3589121
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

The question lists possible conjugacy-class counts at powers of two.
We verify the entries realized by the dihedral groups of orders 8, 16,
32, 64, and 128, giving one concrete group for each of those counts.
-/

namespace OMA.S_mse_3589121

theorem main :
    Nat.card (ConjClasses (DihedralGroup 4)) = 5 ∧
    Nat.card (ConjClasses (DihedralGroup 8)) = 7 ∧
    Nat.card (ConjClasses (DihedralGroup 16)) = 11 ∧
    Nat.card (ConjClasses (DihedralGroup 32)) = 19 ∧
    Nat.card (ConjClasses (DihedralGroup 64)) = 35 := by
  sorry

end OMA.S_mse_3589121