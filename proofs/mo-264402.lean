import OMAStatements.S_mo_264402
import Mathlib

open OMA.S_mo_264402

private lemma case_4 : ∃ a : Fin 4 → ℕ, (∀ i, 0 < a i) ∧ ∃ n : ℕ, lhs a = n := by
  refine ⟨![5, 5, 18, 42], ?_, 2, ?_⟩
  · intro i; fin_cases i <;> decide
  · simp [lhs, Fin.sum_univ_four]
    norm_num

private lemma case_5 : ∃ a : Fin 5 → ℕ, (∀ i, 0 < a i) ∧ ∃ n : ℕ, lhs a = n := by
  refine ⟨![35, 35, 21, 149, 5], ?_, 2, ?_⟩
  · intro i; fin_cases i <;> decide
  · simp [lhs, Fin.sum_univ_five]
    norm_num

private lemma case_6 : ∃ a : Fin 6 → ℕ, (∀ i, 0 < a i) ∧ ∃ n : ℕ, lhs a = n := by
  refine ⟨![3, 3, 3, 3, 58, 98], ?_, 2, ?_⟩
  · intro i; fin_cases i <;> decide
  · simp [lhs, Fin.sum_univ_six]
    norm_num

private lemma case_7 : ∃ a : Fin 7 → ℕ, (∀ i, 0 < a i) ∧ ∃ n : ℕ, lhs a = n := by
  refine ⟨![71, 71, 71, 71, 696, 124, 32], ?_, 2, ?_⟩
  · intro i; fin_cases i <;> decide
  · simp [lhs, Fin.sum_univ_seven]
    norm_num

private lemma case_ge_8 (r : ℕ) :
    ∃ a : Fin (r + 5 + 3) → ℕ, (∀ i, 0 < a i) ∧ ∃ n : ℕ, lhs a = n := by
  let k : ℕ := r + 5
  let Q : ℕ := k ^ 2 + k + 1
  let D2 : ℕ := 5 * k ^ 3 + 25 * k ^ 2 + 22 * k + 5
  let qa : ℕ := k ^ 4 + 13 * k ^ 3 + 36 * k ^ 2 + 20 * k + 2
  let qb : ℕ := r ^ 6 + 32 * r ^ 5 + 409 * r ^ 4 + 2641 * r ^ 3 + 8861 * r ^ 2 + 13783 * r + 6267
  let nz : ℕ := 3 * k ^ 6 + 30 * k ^ 5 + 99 * k ^ 4 + 135 * k ^ 3 + 120 * k ^ 2 + 60 * k + 12
  let X : ℕ := 3 * (k + 2) * D2
  let Z : ℕ := (k + 2) * nz
  let Av : ℕ := (k + 4) * Q * qa
  let Bv : ℕ := (k + 4) * qb
  let S : ℕ := (k + 4) * (k + 2) * Q * D2
  let a : Fin (k + 3) → ℕ :=
    Fin.cons Z (Fin.cons Av (Fin.cons Bv (fun _ : Fin k => X)))
  have hXpos : 0 < X := by positivity
  have hZpos : 0 < Z := by positivity
  have hAvpos : 0 < Av := by positivity
  have hBvpos : 0 < Bv := by positivity
  refine ⟨a, ?_, 2, ?_⟩
  · exact Fin.cases hZpos (Fin.cases hAvpos (Fin.cases hBvpos (fun _ => hXpos)))
  · have hsum_nat : k * X + Z + Av + Bv = S := by
      dsimp only [S, X, Z, Av, Bv, nz, qb, qa, D2, Q, k]
      ring
    have hsum : ∑ j : Fin (k + 3), (a j : ℚ) = (S : ℚ) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [a, Fin.cons_zero, Fin.cons_succ, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsum_q : ((k * X + Z + Av + Bv : ℕ) : ℚ) = (S : ℚ) := by exact_mod_cast hsum_nat
      push_cast at hsum_q
      linarith
    have hXlt : (X : ℚ) < (S : ℚ) := by
      have : X < S := by
        have hk : 1 ≤ k := by omega
        nlinarith
      exact_mod_cast this
    have hZlt : (Z : ℚ) < (S : ℚ) := by
      have : Z < S := by
        have hk : 1 ≤ k := by omega
        nlinarith
      exact_mod_cast this
    have hAvlt : (Av : ℚ) < (S : ℚ) := by
      have : Av < S := by
        have hk : 1 ≤ k := by omega
        nlinarith
      exact_mod_cast this
    have hBvlt : (Bv : ℚ) < (S : ℚ) := by
      have : Bv < S := by
        have hk : 1 ≤ k := by omega
        nlinarith
      exact_mod_cast this
    have hSX : (S : ℚ) - (X : ℚ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hXlt)
    have hSZ : (S : ℚ) - (Z : ℚ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hZlt)
    have hSAv : (S : ℚ) - (Av : ℚ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hAvlt)
    have hSBv : (S : ℚ) - (Bv : ℚ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hBvlt)
    change ∑ i : Fin (k + 3), (a i : ℚ) / ((∑ j : Fin (k + 3), (a j : ℚ)) - (a i : ℚ)) = ((2 : ℕ) : ℚ)
    simp_rw [hsum]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [a, Fin.cons_zero, Fin.cons_succ, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    set rq : ℚ := (r : ℚ)
    set kq : ℚ := rq + 5
    set Pq : ℚ := kq ^ 2 + 4 * kq + 1
    set Qq : ℚ := kq ^ 2 + kq + 1
    have hPpos : 0 < Pq := by positivity
    have hQpos : 0 < Qq := by positivity
    have hk1pos : 0 < kq + 1 := by positivity
    have hk4pos : 0 < kq + 4 := by positivity
    set Aq : ℚ := (4 * (kq + 1) * Pq - 3 * kq) / ((kq + 1) * Pq)
    set Bq : ℚ := ((kq + 4) * Qq + 3 * kq) / ((kq + 4) * Qq)
    have hden1 : (kq + 1) * Pq ≠ 0 := by positivity
    have hden2 : (kq + 4) * Qq ≠ 0 := by positivity
    have hBq1 : Bq + 1 ≠ 0 := by
      have hBpos : 0 < Bq := by positivity
      linarith
    have htermX : (k : ℚ) * ((X : ℚ) / ((S : ℚ) - (X : ℚ))) = 4 - Aq := by
      rw [mul_div_assoc', div_eq_iff hSX]
      have hA_eq : Aq = (4 * (kq + 1) * Pq - 3 * kq) / ((kq + 1) * Pq) := rfl
      rw [hA_eq]
      field_simp [hden1]
      dsimp only [S, X, D2, Q, Pq, Qq, kq, rq, k]
      push_cast
      ring
    have htermZ : (Z : ℚ) / ((S : ℚ) - (Z : ℚ)) = (Aq - Bq) / (Bq + 1) := by
      rw [div_eq_div_iff hSZ hBq1]
      have hA_eq : Aq = (4 * (kq + 1) * Pq - 3 * kq) / ((kq + 1) * Pq) := rfl
      have hB_eq : Bq = ((kq + 4) * Qq + 3 * kq) / ((kq + 4) * Qq) := rfl
      rw [hA_eq, hB_eq]
      field_simp [hden1, hden2]
      dsimp only [S, Z, nz, D2, Q, Pq, Qq, kq, rq, k]
      push_cast
      ring
    have htermAB :
        (Av : ℚ) / ((S : ℚ) - (Av : ℚ)) + (Bv : ℚ) / ((S : ℚ) - (Bv : ℚ)) =
        Bq * (Aq + 1) / (Bq + 1) - 2 := by
      have h1 : ((Av : ℚ) * ((S : ℚ) - (Bv : ℚ)) + (Bv : ℚ) * ((S : ℚ) - (Av : ℚ))) * (Bq + 1) =
          (Bq * (Aq + 1) - 2 * (Bq + 1)) * (((S : ℚ) - (Av : ℚ)) * ((S : ℚ) - (Bv : ℚ))) := by
        have hA_eq : Aq = (4 * (kq + 1) * Pq - 3 * kq) / ((kq + 1) * Pq) := rfl
        have hB_eq : Bq = ((kq + 4) * Qq + 3 * kq) / ((kq + 4) * Qq) := rfl
        rw [hA_eq, hB_eq]
        field_simp [hden1, hden2]
        dsimp only [S, Av, Bv, qa, qb, D2, Q, Pq, Qq, kq, rq, k]
        push_cast
        ring
      rw [div_add_div _ _ hSAv hSBv, div_sub' hBq1, div_eq_div_iff (mul_ne_zero hSAv hSBv) hBq1]
      linarith [h1]
    calc
      (Z : ℚ) / ((S : ℚ) - (Z : ℚ)) +
          ((Av : ℚ) / ((S : ℚ) - (Av : ℚ)) +
            ((Bv : ℚ) / ((S : ℚ) - (Bv : ℚ)) +
              (k : ℚ) * ((X : ℚ) / ((S : ℚ) - (X : ℚ)))))
        = (Z : ℚ) / ((S : ℚ) - (Z : ℚ)) +
            ((Av : ℚ) / ((S : ℚ) - (Av : ℚ)) + (Bv : ℚ) / ((S : ℚ) - (Bv : ℚ))) +
            (k : ℚ) * ((X : ℚ) / ((S : ℚ) - (X : ℚ))) := by ring
      _ = (Aq - Bq) / (Bq + 1) + (Bq * (Aq + 1) / (Bq + 1) - 2) + (4 - Aq) := by
            rw [htermZ, htermAB, htermX]
      _ = ((2 : ℕ) : ℚ) := by
            push_cast
            field_simp [hBq1]
            ring

theorem OMA.solution : type_of% @OMA.S_mo_264402.main := by
  intro m hm
  rcases (show m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ 8 ≤ m by omega) with rfl | rfl | rfl | rfl | h8
  · exact case_4
  · exact case_5
  · exact case_6
  · exact case_7
  · obtain ⟨r, rfl⟩ : ∃ r, m = r + 5 + 3 := ⟨m - 8, by omega⟩
    exact case_ge_8 r
