import OMAStatements.S_mo_221918
import Mathlib

open OMA.S_mo_221918 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_221918.main := by
  intro k C hk hV
  have hn : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by
    have : 0 < 2 * k := by omega
    exact_mod_cast this
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ,
      ∀ i j, A i j = 1 / ((2 * k : ℕ) : ℝ) := ⟨fun _ _ => 1 / ((2 * k : ℕ) : ℝ), fun _ _ => rfl⟩
  have hAA : A * A = A := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [hA, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hAt : A.transpose = A := by
    ext i j
    rw [Matrix.transpose_apply, hA, hA]
  have htr : A.trace = 1 := by
    unfold Matrix.trace
    simp only [Matrix.diag_apply, hA, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  have hpow : ∀ j : ℕ, A ^ (j + 1) = A := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ih, hAA]
  have hquad : ∀ b : Bool, quad A (fun _ => b) = ((2 * k : ℕ) : ℝ) := by
    intro b
    unfold quad
    have hs : sign b * sign b = 1 := by
      cases b <;> simp [sign]
    have hterm : ∀ i j : Fin (2 * k), sign b * A i j * sign b = 1 / ((2 * k : ℕ) : ℝ) := by
      intro i j
      rw [hA, mul_comm (sign b) _, mul_assoc, hs, mul_one]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have h := hV (2 * k) A
  rw [hAt, hAA, htr, one_pow] at h
  have hpk : A ^ k = A := by
    have hall : ∀ j, 1 ≤ j → A ^ j = A := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact pow_one A
      | succ j _ ih => rw [pow_succ, ih, hAA]
    exact hall k hk
  rw [hpk, htr] at h
  have hne : (fun _ : Fin (2 * k) => true) ≠ (fun _ : Fin (2 * k) => false) := by
    intro heq
    have h0 := congrFun heq ⟨0, by omega⟩
    simp at h0
  have hlow : (((2 * k : ℕ) : ℝ) - 1) ^ (2 * k) + (((2 * k : ℕ) : ℝ) - 1) ^ (2 * k)
      ≤ ∑ s : Fin (2 * k) → Bool, |quad A s - 1| ^ (2 * k) := by
    have hsub : ∑ s ∈ ({fun _ => true, fun _ => false} : Finset (Fin (2 * k) → Bool)),
        |quad A s - 1| ^ (2 * k) ≤ ∑ s : Fin (2 * k) → Bool, |quad A s - 1| ^ (2 * k) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun s _ _ => by positivity)
    rw [Finset.sum_pair hne, hquad true, hquad false,
      abs_of_nonneg (by
        have : (1 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by
          have : 1 ≤ 2 * k := by omega
          exact_mod_cast this
        linarith)] at hsub
    exact hsub
  linarith
