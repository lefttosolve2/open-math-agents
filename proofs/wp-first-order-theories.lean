import OMAStatements.S_wp_first_order_theories
open OMA.S_wp_first_order_theories
theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_first_order_theories.main) := fun h =>
  not_lt_of_ge zero_le (h.1 ⟨fun _ => ∅, fun _ => ∅⟩ ∅ 0).2.2.1
