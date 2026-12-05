import OMAStatements.S_mo_37582
import Mathlib

namespace OMA.S_mo_37582

set_option maxRecDepth 100000 in
lemma key : ∀ n ∈ Finset.range 61, Even n → ∀ j ∈ Finset.range (n + 1),
    0 < Cmax n ∧ s n (v n j) * Cmax n < v n j * 2 ^ n := by
  decide +kernel

end OMA.S_mo_37582

theorem OMA.solution : type_of% @OMA.S_mo_37582.main := by
  intro n hn he j hj
  obtain ⟨hC, h⟩ := OMA.S_mo_37582.key n hn he j hj
  have hC' : (0 : ℚ) < (OMA.S_mo_37582.Cmax n : ℚ) := by exact_mod_cast hC
  rw [div_mul_eq_mul_div, lt_div_iff₀ hC']
  exact_mod_cast h
