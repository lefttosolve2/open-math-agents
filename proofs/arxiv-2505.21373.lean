import OMAStatements.S_arxiv_2505_21373

-- Problem: Restricted (2+1)-TQFTs supported by thickened and solid tori
-- Upstream: formal-conjectures statements/arxiv-2505.21373.lean:0 (declaration OMA.S_arxiv_2505_21373.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2505_21373

lemma inv2 (A : Matrix (Fin 2) (Fin 2) ℤ) (h : A.det = 1) :
    J * A⁻¹ * J = !![A 0 0, -A 1 0; -A 0 1, A 1 1] := by
  have hinv : A⁻¹ = !![A 1 1, -A 0 1; -A 1 0, A 0 0] := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.det_fin_two] at h
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  rw [hinv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]

lemma step_entries (A : Matrix (Fin 2) (Fin 2) ℤ) (n k : ℤ) :
    DbNeg n * A * DaPow k = !![A 0 0, A 0 0 * k + A 0 1; n * A 0 0 + A 1 0,
      (n * A 0 0 + A 1 0) * k + n * A 0 1 + A 1 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [DbNeg, DaPow, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> ring

lemma inv_inv_step (a c : ℤ) (B C : Matrix (Fin 2) (Fin 2) ℤ) (hs : OneStep B C)
    (hB : B.det = 1 ∧ B 0 0 = a ∧ (a ∣ B 1 0 - c ∨ a ∣ B 1 0 * c - 1)) :
    C.det = 1 ∧ C 0 0 = a ∧ (a ∣ C 1 0 - c ∨ a ∣ C 1 0 * c - 1) := by
  obtain ⟨hd, h0, hc⟩ := hB
  have hd' := hd
  rw [Matrix.det_fin_two] at hd'
  rcases hs with ⟨n, k, rfl⟩ | rfl
  · rw [step_entries]
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.det_fin_two_of]; rw [h0] at hd' ⊢; linear_combination hd'
    · simp [h0]
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
      rw [h0]
      rcases hc with ⟨t, ht⟩ | ⟨t, ht⟩
      · left; exact ⟨n + t, by linear_combination ht⟩
      · right; exact ⟨n * c + t, by linear_combination ht⟩
  · rw [inv2 B hd]
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.det_fin_two_of]; linear_combination hd'
    · simp [h0]
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
      rw [h0] at hd'
      rcases hc with ⟨t, ht⟩ | ⟨t, ht⟩
      · right; exact ⟨B 0 1 * t - B 1 1, by linear_combination hd' + B 0 1 * ht⟩
      · left; exact ⟨B 0 1 * t - c * B 1 1, by linear_combination c * hd' + B 0 1 * ht⟩


lemma one_step (B A' : Matrix (Fin 2) (Fin 2) ℤ) (hB : B.det = 1) (hA : A'.det = 1)
    (h0 : B 0 0 = A' 0 0) (hpos : 0 ≤ B 0 0) (hc : B 0 0 ∣ A' 1 0 - B 1 0) : OneStep B A' := by
  left
  rw [Matrix.det_fin_two] at hB hA
  obtain ⟨n, hn⟩ := hc
  have hA' : A' = !![A' 0 0, A' 0 1; A' 1 0, A' 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rcases lt_or_eq_of_le hpos with hp | hz
  · -- a > 0
    have hdvd : B 0 0 ∣ (A' 0 1 - B 0 1) * B 1 0 := by
      refine ⟨A' 1 1 - A' 0 1 * n - B 1 1, ?_⟩
      rw [h0] at hB hn ⊢
      linear_combination -hA + hB - A' 0 1 * hn
    have hcop : IsCoprime (B 0 0) (B 1 0) := ⟨B 1 1, -B 0 1, by linear_combination hB⟩
    obtain ⟨k, hk⟩ := hcop.dvd_of_dvd_mul_right hdvd
    refine ⟨n, k, ?_⟩
    rw [step_entries, hA']
    have h11 : (n * B 0 0 + B 1 0) * k + n * B 0 1 + B 1 1 = A' 1 1 := by
      apply mul_left_cancel₀ (ne_of_gt hp)
      rw [h0] at hB hn hk ⊢
      linear_combination -hA + hB - (n * A' 0 0 + B 1 0) * hk - A' 0 1 * hn
    have h10 : n * B 0 0 + B 1 0 = A' 1 0 := by linear_combination -hn
    have h01 : B 0 0 * k + B 0 1 = A' 0 1 := by linear_combination -hk
    rw [h11, h10, h01, h0]
  · -- a = 0
    have hz' : B 0 0 = 0 := hz.symm
    rw [hz', zero_mul] at hn
    have hc' : A' 1 0 = B 1 0 := by linear_combination hn
    rw [hz'] at hB
    rw [← h0, hz'] at hA
    have hb : A' 0 1 = B 0 1 := by
      have hne : B 1 0 ≠ 0 := by
        intro h; rw [h] at hB; simp at hB
      apply mul_right_cancel₀ hne
      rw [hc'] at hA
      linear_combination hB - hA
    refine ⟨0, -B 0 1 * (A' 1 1 - B 1 1), ?_⟩
    rw [step_entries]
    have h11 : (0 * B 0 0 + B 1 0) * (-B 0 1 * (A' 1 1 - B 1 1)) + 0 * B 0 1 + B 1 1 = A' 1 1 := by
      linear_combination (A' 1 1 - B 1 1) * hB
    have e00 : A' 0 0 = B 0 0 := h0.symm
    have e01 : A' 0 1 = B 0 0 * (-B 0 1 * (A' 1 1 - B 1 1)) + B 0 1 := by rw [hz', hb]; ring
    have e10 : A' 1 0 = 0 * B 0 0 + B 1 0 := by rw [hc']; ring
    ext i j; fin_cases i <;> fin_cases j
    · simpa using e00
    · simpa using e01
    · simpa using e10
    · simpa using h11.symm

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_21373.main := by
  intro A A' hA hA' hp h4
  constructor
  · intro h
    clear hA' h4
    have key : A'.det = 1 ∧ A' 0 0 = A 0 0 ∧ (A 0 0 ∣ A' 1 0 - A 1 0 ∨ A 0 0 ∣ A' 1 0 * A 1 0 - 1) := by
      induction h with
      | refl => exact ⟨hA, rfl, Or.inl ⟨0, by ring⟩⟩
      | tail _ hs ih => exact inv_inv_step _ _ _ _ hs ih
    obtain ⟨_, h0, hc⟩ := key
    refine ⟨h0.symm, ?_⟩
    rcases hc with hc | ⟨t, ht⟩
    · left; exact (Int.modEq_iff_dvd.mpr hc)
    · right
      apply Int.ModEq.symm
      apply Int.modEq_iff_dvd.mpr
      exact ⟨t, by linear_combination ht⟩
  · rintro ⟨h0, hc | hc⟩
    · exact Relation.ReflTransGen.single (one_step A A' hA hA' h0 hp hc.dvd)
    · have hAB : OneStep A (J * A⁻¹ * J) := Or.inr rfl
      have hBeq := inv2 A hA
      obtain ⟨t, ht⟩ := hc.symm.dvd
      have hd := hA
      rw [Matrix.det_fin_two] at hd
      have hBdet : (J * A⁻¹ * J).det = 1 := by
        rw [hBeq, Matrix.det_fin_two_of]; linear_combination hd
      refine Relation.ReflTransGen.head hAB (Relation.ReflTransGen.single ?_)
      apply one_step _ _ hBdet hA'
      · rw [hBeq]; simpa using h0
      · rw [hBeq]; simpa using hp
      · rw [hBeq]
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
          Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const]
        exact ⟨A' 1 0 * A 1 1 - A 0 1 * t, by linear_combination -(A' 1 0) * hd - A 0 1 * ht⟩
