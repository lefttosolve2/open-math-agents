import OMAStatements.S_mo_70610
import Mathlib

open OMA.S_mo_70610 in
theorem OMA.solution : type_of% @OMA.S_mo_70610.main := by
  classical
  intro n k hkn ι _ _ H
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hkn
  set A : Fin n → ℕ := fun j => (Finset.univ.filter (fun i => j ∈ Finset.image (H i) Finset.univ)).card with hA
  have hsum : ∑ j, A j ≤ k * Fintype.card ι := by
    have : ∑ j, A j = ∑ i, (Finset.image (H i) Finset.univ).card := by
      simp only [hA, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.card_filter]
      congr 1
      ext j; simp
    rw [this]
    calc ∑ i, (Finset.image (H i) Finset.univ).card ≤ ∑ _i : ι, k := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact (Finset.card_image_le).trans (by simp)
      _ = k * Fintype.card ι := by simp [mul_comm]
  have hex : ∃ j, A j * n ≤ k * Fintype.card ι := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ _j : Fin n, k * Fintype.card ι < ∑ j, A j * n :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j _ => hcon j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    rw [← Finset.sum_mul] at h1
    have := Nat.mul_le_mul_right n hsum
    nlinarith
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, fun C hC => ?_⟩
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ i, ip (bucketVec (H i)) (coord j C) = (if j ∈ Finset.image (H i) Finset.univ then C else -C) := by
    intro i
    unfold ip bucketVec coord
    rw [Finset.sum_eq_single j]
    · by_cases h : j ∈ Finset.image (H i) Finset.univ <;> simp [h]
    · intro b _ hb; simp [hb]
    · simp
  have hmean : -C ≤ meanIp H (coord j C) := by
    unfold meanIp
    rw [le_div_iff₀ hcard]
    have : ∑ _i : ι, (-C) ≤ ∑ i, ip (bucketVec (H i)) (coord j C) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [key]; split_ifs <;> linarith
    simp at this
    linarith
  have hsub : (Finset.univ.filter (fun i => aboveMean H (coord j C) i)).card ≤ A j := by
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_contra hno
    unfold aboveMean at hi
    rw [key, if_neg hno] at hi
    linarith
  unfold fracAbove
  have h2 : ((Finset.univ.filter (fun i => aboveMean H (coord j C) i)).card : ℝ) ≤ A j := by exact_mod_cast hsub
  have h3 : (A j : ℝ) * n ≤ k * Fintype.card ι := by exact_mod_cast hj
  rw [div_le_div_iff₀ hcard hnr]
  nlinarith
