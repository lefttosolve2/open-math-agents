import OMAStatements.S_mo_150906

/-!
# mo-150906: the expected number of local-maximum values is `O(N)`

A labeling of `N` vertices has at most `N` distinct local-maximum values (they form the image of
`Fin N`), so the average over all labelings is at most `N`; `c = 1` works.
-/

-- Problem: Expected number of distinct local maxima of a random labeling
-- Credit: @SulkBash

open OMA.S_mo_150906 in
theorem OMA.solution : type_of% @OMA.S_mo_150906.main := by
  refine ⟨1, one_pos, fun N G _ => ?_⟩
  have hcard : ∀ σ : Equiv.Perm (Fin N), (localMaximaCard G σ : ℝ) ≤ N := by
    intro σ
    have h : localMaximaCard G σ ≤ N := by
      unfold localMaximaCard localMaximaValues
      classical
      calc (Finset.univ.image (fun i : Fin N => localMaximum G σ i)).card
          ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_image_le
        _ = N := by simp
    exact_mod_cast h
  have hpos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  unfold expectedLocalMaxima
  rw [div_le_iff₀ hpos, one_mul]
  calc ∑ σ : Equiv.Perm (Fin N), (localMaximaCard G σ : ℝ)
      ≤ ∑ _σ : Equiv.Perm (Fin N), (N : ℝ) := Finset.sum_le_sum (fun σ _ => hcard σ)
    _ = (N : ℝ) * (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
