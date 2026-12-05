import OMAStatements.S_mo_92470
import Mathlib

/-!
Meet in the middle. The sets of half sums are images of the cubes `Fin k → Bool`, which have
`2 ^ k` elements. Reindexing the sum over `Fin n` along `halfSplit n` splits every selected sum
as the sum of the selected sums of its two halves; conversely two half choices glue into one
choice through `(halfSplit n).symm`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_92470.main := by
  intro m n B A b _ _ L R target
  have hcard : ∀ {k : ℕ} (C : Fin m → Fin k → ℕ), (OMA.S_mo_92470.sums C).card ≤ 2 ^ k := by
    intro k C
    unfold OMA.S_mo_92470.sums
    refine Finset.card_image_le.trans ?_
    simp
  have hmem : ∀ {k : ℕ} (C : Fin m → Fin k → ℕ) (y : Fin m → ℤ),
      y ∈ OMA.S_mo_92470.sums C ↔ ∃ x, OMA.S_mo_92470.selectedSum C x = y := by
    intro k C y
    unfold OMA.S_mo_92470.sums
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
  have hsplit : ∀ x : Fin n → Bool, OMA.S_mo_92470.selectedSum A x =
      OMA.S_mo_92470.selectedSum L (fun j => x (OMA.S_mo_92470.halfSplit n (Sum.inl j))) +
      OMA.S_mo_92470.selectedSum R (fun j => x (OMA.S_mo_92470.halfSplit n (Sum.inr j))) := by
    intro x
    funext i
    simp only [OMA.S_mo_92470.selectedSum, Pi.add_apply, L, R]
    rw [← Equiv.sum_comp (OMA.S_mo_92470.halfSplit n), Fintype.sum_sum_type]
  refine ⟨hcard L, hcard R, ?_⟩
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨_, (hmem L _).2 ⟨fun j => x (OMA.S_mo_92470.halfSplit n (Sum.inl j)), rfl⟩,
      (hmem R _).2 ⟨fun j => x (OMA.S_mo_92470.halfSplit n (Sum.inr j)), ?_⟩⟩
    rw [← hx, hsplit x, add_sub_cancel_left]
  · rintro ⟨y, hy, hy'⟩
    obtain ⟨xL, rfl⟩ := (hmem L y).1 hy
    obtain ⟨xR, hxR⟩ := (hmem R _).1 hy'
    refine ⟨fun j => Sum.elim xL xR ((OMA.S_mo_92470.halfSplit n).symm j), ?_⟩
    rw [hsplit]
    simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    rw [hxR, add_sub_cancel]
