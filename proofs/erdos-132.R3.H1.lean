import OMAReductions.R_erdos_132_R3
import Mathlib

/-!
# Proof of `erdos-132.R3.H1`

Bridge: `n`-point sets exist in the plane, so the uniform bound gives `M ≤ minRareCount n` eventually,
and hence `minRareCount n → ∞` over the reals.
-/

theorem OMA.solution : OMA.R_erdos_132_R3.H1 := by
  rintro ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  rw [Filter.tendsto_atTop]
  intro b
  filter_upwards [h2 ⌈b⌉₊] with n hn
  obtain ⟨A, hA⟩ := Infinite.exists_subset_card_eq (EuclideanSpace ℝ (Fin 2)) n
  have hne : {k : ℕ | ∃ A : Finset (EuclideanSpace ℝ (Fin 2)), A.card = n ∧
      (OMA.S_erdos_132.rareDistances A).card = k}.Nonempty := ⟨_, A, hA, rfl⟩
  have hle : ⌈b⌉₊ ≤ OMA.S_erdos_132.minRareCount n := by
    unfold OMA.S_erdos_132.minRareCount
    apply le_csInf hne
    rintro k ⟨B, hB, rfl⟩
    exact hn B hB
  calc b ≤ (⌈b⌉₊ : ℝ) := Nat.le_ceil b
    _ ≤ _ := by exact_mod_cast hle
