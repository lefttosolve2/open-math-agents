import OMAStatements.S_mo_212518
open OMA.S_mo_212518
open Filter Polynomial
namespace OMAAux_S_mo_212518
open Filter Polynomial
theorem main_aux :
    ∀ P : ℕ → Polynomial ℝ,
      P 0 = 1 → P 1 = 1 + X ^ 2 →
      (∀ n, P (n + 2) = (1 + X) * P (n + 1) + (X ^ 3 - X) * P n) →
      ¬ ∃ f : ℕ × ℕ → ℝ,
        Tendsto (fun p : ℕ × ℕ => (P p.1).coeff p.2 / f p)
          (atTop ×ˢ atTop) (nhds 1)  := by
  rintro P _ _ _ ⟨f, hf⟩
  have ne : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, (P p.1).coeff p.2 / f p ≠ 0 := hf.eventually_ne one_ne_zero
  rw [prod_atTop_atTop_eq, eventually_atTop] at ne
  obtain ⟨⟨a, b⟩, h⟩ := ne
  have := h (a, max b ((P a).natDegree + 1)) ⟨le_rfl, le_max_left _ _⟩
  apply this
  rw [coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)), zero_div]
end OMAAux_S_mo_212518

theorem OMA.solution : type_of% @OMA.S_mo_212518.main := by exact @OMAAux_S_mo_212518.main_aux
