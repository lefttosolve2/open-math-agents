import OMAStatements.S_mo_219262
open OMA.S_mo_219262
namespace OMAAux_S_mo_219262

theorem main_aux : ∀ (N d : ℕ) (ζ : ℂ), ζ ^ N = 1 → ζ ^ d ≠ 1 →
    ∑ k ∈ Finset.range N, ζ ^ (d * k) = 0  := by
  intro N d ζ h1 h2
  have e : ∑ k ∈ Finset.range N, ζ ^ (d * k) = ∑ k ∈ Finset.range N, (ζ ^ d) ^ k := by
    simp [pow_mul]
  rw [e, geom_sum_eq h2, ← pow_mul, mul_comm, pow_mul, h1]
  simp
end OMAAux_S_mo_219262

theorem OMA.solution : type_of% @OMA.S_mo_219262.main := by exact @OMAAux_S_mo_219262.main_aux
