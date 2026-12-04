import OMAStatements.S_mo_326335

open OMA.S_mo_326335

private theorem sumTrunc (J : ℕ) (z τ : ℂ) (hτ : 0 < τ.im) :
    truncated J z τ = truncated 0 z τ + correction J z τ := by
  have hs := (summable_jacobiTheta₂_term_iff z τ).mpr hτ
  have h : Summable (fun n : ℕ => jacobiTheta₂_term ((n : ℤ) - J) z τ) :=
    hs.comp_injective (fun _ _ h => Nat.cast_injective (sub_left_inj.mp h))
  unfold truncated correction
  rw [← h.sum_add_tsum_nat_add J]
  rw [add_comm]
  congr 1
  apply tsum_congr
  intro n
  push_cast
  simp

private theorem reflectedTerm (n : ℤ) (z τ : ℂ) :
    jacobiTheta₂_term (-n) z τ = jacobiTheta₂_term n (-z) τ := by
  unfold jacobiTheta₂_term
  congr 1
  push_cast
  ring

theorem OMA.solution : type_of% @OMA.S_mo_326335.main := by
  intro J z τ hτ
  refine ⟨sumTrunc J z τ hτ, ?_⟩
  rw [sumTrunc J z τ hτ, sumTrunc J (-z) τ hτ]
  have hs := (summable_jacobiTheta₂_term_iff z τ).mpr hτ
  have hrs := (summable_jacobiTheta₂_term_iff (-z) τ).mpr hτ
  have hn : Summable (fun n : ℕ => jacobiTheta₂_term (n : ℤ) z τ) :=
    hs.comp_injective Nat.cast_injective
  have hr : Summable (fun n : ℕ => jacobiTheta₂_term (n : ℤ) (-z) τ) :=
    hrs.comp_injective Nat.cast_injective
  have htail : Summable (fun n : ℕ => jacobiTheta₂_term (↑(n + 1 : ℕ) : ℤ) (-z) τ) :=
    hr.comp_injective (fun _ _ h => Nat.add_right_cancel h)
  have heq := tsum_nat_add_neg_add_one hs
  simp_rw [reflectedTerm, ← Int.natCast_succ] at heq
  rw [hn.tsum_add htail] at heq
  have hz0 : jacobiTheta₂_term 0 (-z) τ = 1 := by simp [jacobiTheta₂_term]
  have hsplit := hr.tsum_eq_zero_add
  simp only [Nat.cast_zero, hz0] at hsplit
  unfold truncated jacobiTheta₂
  simp only [Nat.cast_zero, sub_zero]
  rw [← heq, hsplit]
  abel
