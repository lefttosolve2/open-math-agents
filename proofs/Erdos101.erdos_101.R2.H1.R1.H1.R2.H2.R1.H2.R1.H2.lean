import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1_H2_R1

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R1.H2.R1
-- Credit: @Fd44fdg

open scoped Classical BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1_H2_R1.H2 := by
  intro E S T i j G δ hS hsum
  let F : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → Finset E := fun a =>
    T.filter fun e => G a.1 a.2 ≠ 0 ∧ G (i e) a.2 ≠ 0 ∧ G a.1 (j e) ≠ 0 ∧
      G (i e) (j e) * G a.1 a.2 = G (i e) a.2 * G a.1 (j e)
  have hSS_nonempty : (S ×ˢ S).Nonempty := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hS
    exact ⟨(x, x), Finset.mem_product.mpr ⟨hx, hx⟩⟩
  have hex : ∃ a ∈ S ×ˢ S, δ * (S.card : ℝ) ^ 2 ≤ ((F a).card : ℝ) := by
    by_contra! hlt
    have hsum_lt :
        ∑ a ∈ S ×ˢ S, ((F a).card : ℝ) < ∑ _a ∈ S ×ˢ S, (δ * (S.card : ℝ) ^ 2) :=
      Finset.sum_lt_sum_of_nonempty hSS_nonempty hlt
    have hconst :
        ∑ _a ∈ S ×ˢ S, (δ * (S.card : ℝ) ^ 2) = δ * (S.card : ℝ) ^ 4 := by
      rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]
      push_cast
      ring
    rw [hconst] at hsum_lt
    exact not_lt_of_ge hsum hsum_lt
  obtain ⟨a, _, ha_card⟩ := hex
  refine ⟨F a, Finset.filter_subset _ T, ha_card, ?_⟩
  let A : EuclideanSpace ℝ (Fin 2) → ℝˣ := fun x =>
    if h : G x a.2 ≠ 0 then Units.mk0 (G x a.2) h else 1
  let C : EuclideanSpace ℝ (Fin 2) → ℝˣ := fun y =>
    if h : G a.1 a.2 ≠ 0 ∧ G a.1 y ≠ 0 then
      Units.mk0 (G a.1 a.2 / G a.1 y) (div_ne_zero h.1 h.2)
    else 1
  refine ⟨A, C, fun e he => ?_⟩
  obtain ⟨_, ha12, hie, hje, heq⟩ := Finset.mem_filter.mp he
  have hA : (A (i e) : ℝ) = G (i e) a.2 := by
    simp only [A, dif_pos hie, Units.val_mk0]
  have hC : (C (j e) : ℝ) = G a.1 a.2 / G a.1 (j e) := by
    simp only [C, dif_pos (And.intro ha12 hje), Units.val_mk0]
  rw [hA, hC]
  field_simp [hje]
  exact heq.trans (mul_comm _ _)
