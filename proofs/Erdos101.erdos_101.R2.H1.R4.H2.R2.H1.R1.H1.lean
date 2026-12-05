import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4_H2_R2_H1_R1

-- Step Erdos101.erdos_101.R2.H1.R4.H2.R2.H1.R1.H1: with fibre sizes n_y = #{a ∈ T' | f a = y}
-- over y ∈ f(T'), ∑ n_y = |T'| and ∑ n_y² counts ordered pairs with equal images, that is the
-- off-diagonal collisions plus the |T'| diagonal pairs. Cauchy–Schwarz (∑ n_y)² ≤ |f(T')| ∑ n_y²
-- is Mathlib's `sq_sum_le_card_mul_sum_sq`.
-- Credit: @58trgrgy2s-oss

namespace OMA.P_Erdos101_erdos_101_R2_H1_R4_H2_R2_H1_R1_H1

theorem fibre_cs (α β : Type) [DecidableEq α] [DecidableEq β] (T : Finset α) (f : α → β) :
    (T.card : ℝ) ^ 2 ≤ ((T.image f).card : ℝ) *
      (((T.offDiag.filter (fun p => f p.1 = f p.2)).card : ℝ) + (T.card : ℝ)) := by
  set n : β → ℕ := fun y => (T.filter (fun a => f a = y)).card with hn
  have hsum : ∑ y ∈ T.image f, n y = T.card := (Finset.card_eq_sum_card_image f T).symm
  have hcoll : ((T ×ˢ T).filter (fun p => f p.1 = f p.2)).card = ∑ y ∈ T.image f, n y ^ 2 := by
    rw [Finset.card_filter, Finset.sum_product]
    have h : ∀ a ∈ T, (∑ b ∈ T, if f a = f b then 1 else 0) = n (f a) := by
      intro a _
      show _ = (T.filter (fun b => f b = f a)).card
      rw [Finset.card_filter]
      exact Finset.sum_congr rfl (fun b _ => by simp only [eq_comm])
    rw [Finset.sum_congr rfl h, Finset.sum_comp]
    exact Finset.sum_congr rfl (fun y _ => by rw [smul_eq_mul, sq])
  have hsplit : ((T ×ˢ T).filter (fun p => f p.1 = f p.2)).card =
      (T.offDiag.filter (fun p => f p.1 = f p.2)).card + T.card := by
    rw [← Finset.card_filter_add_card_filter_not (fun p : α × α => p.1 = p.2)]
    have h1 : ((T ×ˢ T).filter (fun p => f p.1 = f p.2)).filter (fun p => p.1 = p.2) =
        T.diag := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_diag]
      constructor
      · rintro ⟨⟨⟨ha, -⟩, -⟩, rfl⟩; exact ⟨ha, rfl⟩
      · rintro ⟨ha, rfl⟩; exact ⟨⟨⟨ha, ha⟩, rfl⟩, rfl⟩
    have h2 : ((T ×ˢ T).filter (fun p => f p.1 = f p.2)).filter (fun p => ¬ p.1 = p.2) =
        T.offDiag.filter (fun p => f p.1 = f p.2) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
      tauto
    rw [h1, h2, Finset.diag_card]
    ring
  have hcs := sq_sum_le_card_mul_sum_sq (s := T.image f) (f := fun y => (n y : ℝ))
  have e1 : (∑ y ∈ T.image f, (n y : ℝ)) = T.card := by exact_mod_cast hsum
  have e2 : (∑ y ∈ T.image f, (n y : ℝ) ^ 2) =
      ((T.offDiag.filter (fun p => f p.1 = f p.2)).card : ℝ) + (T.card : ℝ) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) (hcoll.symm.trans hsplit)
    push_cast at this
    exact this
  rw [e1, e2] at hcs
  exact hcs

end OMA.P_Erdos101_erdos_101_R2_H1_R4_H2_R2_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R2_H1_R1.H1 := by
  intro α β _ _ T' f
  convert OMA.P_Erdos101_erdos_101_R2_H1_R4_H2_R2_H1_R1_H1.fibre_cs α β T' f
