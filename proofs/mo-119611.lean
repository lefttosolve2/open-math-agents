import OMAStatements.S_mo_119611
import Mathlib

open scoped ArithmeticFunction.sigma

theorem OMA.solution : type_of% @OMA.S_mo_119611.main := by
  have hfinite :
      ∀ n : Fin 301, n.val = 0 ∨
        (σ 1 (σ 1 n.val - n.val) = n.val ↔
           (n.val = 4 ∨ n.val = 8 ∨ n.val = 32 ∨ n.val = 128)) := by
    set_option maxRecDepth 8192 in
      decide
  intro n hn hle
  have hlt : n < 301 := by omega
  have hh := hfinite ⟨n, hlt⟩
  change n = 0 ∨
    (σ 1 (σ 1 n - n) = n ↔ (n = 4 ∨ n = 8 ∨ n = 32 ∨ n = 128)) at hh
  rcases hh with hz | hh
  · omega
  · exact hh
