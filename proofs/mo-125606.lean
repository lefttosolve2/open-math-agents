import OMAStatements.S_mo_125606

open OMA.S_mo_125606

namespace OMA.P_mo_125606

lemma pigeon {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : ∃ l, i ≤ l ∧ σ l ≤ i := by
  by_contra h
  push_neg at h
  have hc := Finset.card_le_card_of_injOn (s := Finset.Ici i) (t := Finset.Ioi i) σ
    (fun l hl => by
      simp only [Finset.coe_Ici, Set.mem_Ici] at hl
      simp only [Finset.coe_Ioi, Set.mem_Ioi]
      exact h l hl)
    (σ.injective.injOn)
  rw [Fin.card_Ici, Fin.card_Ioi] at hc
  have := i.isLt
  omega

lemma detB_zero {n : ℕ} (a b : Fin n → ℕ) (ha : StrictMono a) (hb : StrictMono b)
    (i : Fin n) (hi : a i < b i) : (B a b).det = 0 := by
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  obtain ⟨l, hl1, hl2⟩ := pigeon σ i
  have h1 : a (σ l) < b l :=
    lt_of_le_of_lt (ha.monotone hl2) (lt_of_lt_of_le hi (hb.monotone hl1))
  have h0 : ∏ k, B a b (σ k) k = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ l)
    simp [B, Nat.choose_eq_zero_of_lt h1]
  rw [h0, smul_zero]

end OMA.P_mo_125606

theorem OMA.solution : type_of% @OMA.S_mo_125606.main := by
  refine ⟨fun n a b ha hb => ⟨?_, ?_⟩, fun n a b ha hb => ?_⟩
  · rintro ⟨i, hi⟩
    unfold binomSchur
    rw [OMA.P_mo_125606.detB_zero a b ha hb i hi, zero_div]
  · unfold binomSchur shifted
    have hB : B a b = Matrix.of fun i j =>
        ((b j).factorial : ℚ)⁻¹ * ((a i).descFactorial (b j) : ℚ) := by
      ext i j
      simp only [B, Matrix.of_apply]
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      push_cast
      have : ((b j).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
      field_simp
    have hm := Matrix.det_mul_row (fun j => ((b j).factorial : ℚ)⁻¹)
      (Matrix.of fun i j => ((a i).descFactorial (b j) : ℚ))
    simp only [Matrix.of_apply] at hm
    rw [hB, hm, Finset.prod_inv_distrib]
    ring
  · have hV : V (a ∘ Fin.succ) ≠ 0 := by
      unfold V
      rw [Matrix.det_vandermonde_ne_zero_iff]
      intro x y hxy
      have := Nat.cast_injective hxy
      exact Fin.succ_injective _ (ha.injective this)
    unfold binomSchur
    rw [Matrix.det_succ_row_zero]
    have hsum : (∑ j : Fin (n+1), (-1 : ℚ)^j.val * ((a 0).choose (b j) : ℚ) *
        ((B (a ∘ Fin.succ) (b ∘ j.succAbove)).det / V (a ∘ Fin.succ))) =
        (∑ j : Fin (n+1), (-1 : ℚ)^(j : ℕ) * B a b 0 j *
          ((B a b).submatrix Fin.succ j.succAbove).det) / V (a ∘ Fin.succ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_div_assoc]
      rfl
    rw [hsum]
    field_simp
