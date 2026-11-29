import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R4

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R3.H2.R4.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R3.H2.R4
-- Credit: @josusanmartin
-- The three blocks and the three residue classes each cover all of S except at most two points, so if two parts are below (1 + c0) times their share, the third part is at least its share minus the excess, and the shares add up to at most S.card.

lemma oma_shift_card (a b : ℕ) (S : Finset ℕ) :
    ((Finset.Icc 1 b).filter (fun j => a + j ∈ S)).card =
      (S.filter (fun x => a < x ∧ x ≤ a + b)).card := by
  rw [← Finset.card_image_of_injective ((Finset.Icc 1 b).filter (fun j => a + j ∈ S))
    (add_right_injective a)]
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨j, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    exact ⟨h3, by omega, by omega⟩
  · rintro ⟨h3, h1, h2⟩
    refine ⟨x - a, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
    rwa [Nat.add_sub_cancel' h1.le]

lemma oma_step_card (r b : ℕ) (S : Finset ℕ) :
    ((Finset.Icc 1 b).filter (fun j => r + 3 * j ∈ S)).card =
      (S.filter (fun x => r < x ∧ x ≤ r + 3 * b ∧ x % 3 = r % 3)).card := by
  have hinj : Function.Injective (fun j : ℕ => r + 3 * j) := by
    intro a b h
    simp only at h
    omega
  rw [← Finset.card_image_of_injective ((Finset.Icc 1 b).filter (fun j => r + 3 * j ∈ S)) hinj]
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨j, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    exact ⟨h3, by omega, by omega, by omega⟩
  · rintro ⟨h3, h1, h2, h4⟩
    refine ⟨(x - r) / 3, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
    have e : r + 3 * ((x - r) / 3) = x := by omega
    rwa [e]

lemma oma_card4 {s A B C D : Finset ℕ} (h : s ⊆ A ∪ B ∪ C ∪ D) :
    s.card ≤ A.card + B.card + C.card + D.card := by
  have u1 := Finset.card_union_le (A ∪ B ∪ C) D
  have u2 := Finset.card_union_le (A ∪ B) C
  have u3 := Finset.card_union_le A B
  have := Finset.card_le_card h
  omega

lemma oma_blocks (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N) :
    S.card ≤ ((Finset.Icc 1 (N / 3)).filter (fun j => 0 * (N / 3) + j ∈ S)).card +
      ((Finset.Icc 1 (N / 3)).filter (fun j => 1 * (N / 3) + j ∈ S)).card +
      ((Finset.Icc 1 (N / 3)).filter (fun j => 2 * (N / 3) + j ∈ S)).card + 2 := by
  rw [oma_shift_card, oma_shift_card, oma_shift_card]
  have hsub : S ⊆ S.filter (fun x => 0 * (N / 3) < x ∧ x ≤ 0 * (N / 3) + N / 3) ∪
      S.filter (fun x => 1 * (N / 3) < x ∧ x ≤ 1 * (N / 3) + N / 3) ∪
      S.filter (fun x => 2 * (N / 3) < x ∧ x ≤ 2 * (N / 3) + N / 3) ∪
      Finset.Icc (3 * (N / 3) + 1) N := by
    intro x hx
    have hx' := Finset.mem_Icc.mp (hS hx)
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, hx, true_and]
    omega
  have h := oma_card4 hsub
  rw [Nat.card_Icc] at h
  omega

lemma oma_resid (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N) :
    S.card ≤ ((Finset.Icc 1 ((N - 0) / 3)).filter (fun j => 0 + 3 * j ∈ S)).card +
      ((Finset.Icc 1 ((N - 1) / 3)).filter (fun j => 1 + 3 * j ∈ S)).card +
      ((Finset.Icc 1 ((N - 2) / 3)).filter (fun j => 2 + 3 * j ∈ S)).card + 2 := by
  rw [oma_step_card, oma_step_card, oma_step_card]
  have hsub : S ⊆ S.filter (fun x => 0 < x ∧ x ≤ 0 + 3 * ((N - 0) / 3) ∧ x % 3 = 0 % 3) ∪
      S.filter (fun x => 1 < x ∧ x ≤ 1 + 3 * ((N - 1) / 3) ∧ x % 3 = 1 % 3) ∪
      S.filter (fun x => 2 < x ∧ x ≤ 2 + 3 * ((N - 2) / 3) ∧ x % 3 = 2 % 3) ∪
      ({1, 2} : Finset ℕ) := by
    intro x hx
    have hx' := Finset.mem_Icc.mp (hS hx)
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      hx, true_and]
    omega
  have h := oma_card4 hsub
  have h2 : ({1, 2} : Finset ℕ).card = 2 := by decide
  omega

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R3_H2_R4.H1 := by
  intro N S c0 hN hS hc0 h1 h2
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hs0 : (0 : ℝ) ≤ (S.card : ℝ) := by positivity
  have hd0 : (0 : ℝ) ≤ (S.card : ℝ) / N := by positivity
  have hA := (Nat.cast_le (α := ℝ)).mpr (oma_blocks N S hS)
  have hB := (Nat.cast_le (α := ℝ)).mpr (oma_resid N S hS)
  push_cast at hA hB
  have u0 := h1 0 (by norm_num)
  have u1 := h1 1 (by norm_num)
  have u2 := h1 2 (by norm_num)
  have v0 := h2 0 (by norm_num)
  have v1 := h2 1 (by norm_num)
  have v2 := h2 2 (by norm_num)
  have hm : (3 : ℝ) * ((N / 3 : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : 3 * (N / 3) ≤ N)
  have he : (S.card : ℝ) / N * (3 * ((N / 3 : ℕ) : ℝ)) ≤ S.card := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hNpos]
    exact mul_le_mul_of_nonneg_left hm hs0
  have hmsum : (((N - 0) / 3 : ℕ) : ℝ) + (((N - 1) / 3 : ℕ) : ℝ) + (((N - 2) / 3 : ℕ) : ℝ) ≤ N := by
    exact_mod_cast (by omega : (N - 0) / 3 + (N - 1) / 3 + (N - 2) / 3 ≤ N)
  have hesum : (S.card : ℝ) / N * ((((N - 0) / 3 : ℕ) : ℝ) + (((N - 1) / 3 : ℕ) : ℝ) +
      (((N - 2) / 3 : ℕ) : ℝ)) ≤ S.card := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hNpos]
    exact mul_le_mul_of_nonneg_left hmsum hs0
  have hcd : 0 ≤ c0 * ((S.card : ℝ) / N) := by positivity
  have k0 : c0 * ((S.card : ℝ) / N) * ((((N - 1) / 3 : ℕ) : ℝ) + (((N - 2) / 3 : ℕ) : ℝ)) ≤
      c0 * ((S.card : ℝ) / N) * (3 * (((N - 0) / 3 : ℕ) : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ hcd
    exact_mod_cast (by omega : (N - 1) / 3 + (N - 2) / 3 ≤ 3 * ((N - 0) / 3))
  have k1 : c0 * ((S.card : ℝ) / N) * ((((N - 0) / 3 : ℕ) : ℝ) + (((N - 2) / 3 : ℕ) : ℝ)) ≤
      c0 * ((S.card : ℝ) / N) * (3 * (((N - 1) / 3 : ℕ) : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ hcd
    exact_mod_cast (by omega : (N - 0) / 3 + (N - 2) / 3 ≤ 3 * ((N - 1) / 3))
  have k2 : c0 * ((S.card : ℝ) / N) * ((((N - 0) / 3 : ℕ) : ℝ) + (((N - 1) / 3 : ℕ) : ℝ)) ≤
      c0 * ((S.card : ℝ) / N) * (3 * (((N - 2) / 3 : ℕ) : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ hcd
    exact_mod_cast (by omega : (N - 0) / 3 + (N - 1) / 3 ≤ 3 * ((N - 2) / 3))
  refine ⟨fun t ht => ?_, fun r hr => ?_⟩
  · interval_cases t <;> linarith
  · interval_cases r <;> linarith
