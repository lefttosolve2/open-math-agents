import OMAStatements.S_mo_423839
import Mathlib
open OMA.S_mo_423839
namespace OMAAux_S_mo_423839

theorem main_aux : ¬ (∀ K L M : ℤ, Int.gcd (Int.gcd K L : ℤ) M = 1 → M.natAbs ≤ L.natAbs → L.natAbs ≤ K.natAbs →
      ∀ n : ℤ × ℤ × ℤ, K * n.1 + L * n.2.1 + M * n.2.2 = 0 →
        ∃ a b : ℤ, n = (a * -L + b * 0, a * K + b * -M, a * 0 + b * L)) := by
  intro h
  obtain ⟨a, b, hab⟩ := h 3 2 1 (by decide) (by decide) (by decide) (1, 0, -3) (by norm_num)
  have := congrArg Prod.fst hab
  simp at this
  omega
end OMAAux_S_mo_423839

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423839.main) := by exact @OMAAux_S_mo_423839.main_aux
