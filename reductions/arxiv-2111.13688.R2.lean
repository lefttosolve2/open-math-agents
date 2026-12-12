import OMAStatements.S_arxiv_2111_13688

/-!
Reduction of `arxiv-2111.13688` (Strong Lonely Runner Conjecture, obstruction form):
1. Unconditionally normalizes the positive speed vector `w` by its minimum `m = min_i w i > 0`,
   replacing `∃ i, t * w i ≤ N` with the explicit time bound `0 ≤ t ∧ t ≤ N` on normalized
   speeds `∀ i, 1 ≤ w i` with `∃ i₀, w i₀ = 1`.
2. Splits dimension `d ≥ 1` into `1 ≤ d ≤ 4` (`H1`) and `5 ≤ d` (`H2`).
-/

namespace OMA.R_arxiv_2111_13688_R2

/-- Normalized Strong Lonely Runner Conjecture for `1 ≤ d ≤ 4`. -/
def H1 : Prop :=
  ∀ d : ℕ, 1 ≤ d → d ≤ 4 →
    ∃ N : ℕ, 1 ≤ N ∧ ∀ w : Fin (d + 1) → ℝ, (∀ i, 1 ≤ w i) → (∃ i₀, w i₀ = 1) →
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ (N : ℝ) ∧
        ∀ i, (1 : ℝ) / ((d : ℝ) + 2) ≤ Int.fract (t * w i) ∧
          Int.fract (t * w i) ≤ 1 - 1 / ((d : ℝ) + 2)

/-- Normalized Strong Lonely Runner Conjecture for `5 ≤ d`. -/
def H2 : Prop :=
  ∀ d : ℕ, 5 ≤ d →
    ∃ N : ℕ, 1 ≤ N ∧ ∀ w : Fin (d + 1) → ℝ, (∀ i, 1 ≤ w i) → (∃ i₀, w i₀ = 1) →
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ (N : ℝ) ∧
        ∀ i, (1 : ℝ) / ((d : ℝ) + 2) ≤ Int.fract (t * w i) ∧
          Int.fract (t * w i) ≤ 1 - 1 / ((d : ℝ) + 2)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2111_13688.main := by
  intro h1 h2 d hd
  have hnorm :
      ∃ N : ℕ, 1 ≤ N ∧ ∀ w : Fin (d + 1) → ℝ, (∀ i, 1 ≤ w i) → (∃ i₀, w i₀ = 1) →
        ∃ t : ℝ, 0 ≤ t ∧ t ≤ (N : ℝ) ∧
          ∀ i, (1 : ℝ) / ((d : ℝ) + 2) ≤ Int.fract (t * w i) ∧
            Int.fract (t * w i) ≤ 1 - 1 / ((d : ℝ) + 2) := by
    by_cases h4 : d ≤ 4
    · exact h1 d hd h4
    · exact h2 d (by omega)
  obtain ⟨N, hN, hNw⟩ := hnorm
  refine ⟨N, hN, fun w hw => ?_⟩
  obtain ⟨i₀, _, hi₀min⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  have hmpos : 0 < w i₀ := hw i₀
  let w' : Fin (d + 1) → ℝ := fun i => w i / w i₀
  have hw'ge : ∀ i, 1 ≤ w' i := fun i => (one_le_div hmpos).mpr (hi₀min i (Finset.mem_univ i))
  have hw'one : ∃ j, w' j = 1 := ⟨i₀, div_self hmpos.ne'⟩
  obtain ⟨t', ht'0, ht'N, ht'frac⟩ := hNw w' hw'ge hw'one
  refine ⟨t' / w i₀, div_nonneg ht'0 hmpos.le, ?_, ?_⟩
  · refine ⟨i₀, ?_⟩
    rw [div_mul_cancel₀ t' hmpos.ne']
    exact ht'N
  · intro i
    have hmul : (t' / w i₀) * w i = t' * w' i := by
      dsimp [w']
      ring
    rw [hmul]
    exact ht'frac i

end OMA.R_arxiv_2111_13688_R2
