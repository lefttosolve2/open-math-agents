import OMAStatements.S_arxiv_2203_11037
import Mathlib

/-!
Positivity on the octant follows from the recurrence by induction on n and then on m, since one
of the two summands is positive by induction and the other is nonnegative. The increment
recurrences are the recurrence divided by Z (n - 1, m) and by Z (n, m - 1). For the two-row
formula, the first row is Z (2, 1) times a product of weights, and induction on k with the
recurrence on the second row gives Z (k + 2, 2) as Z (2, 1) times the stated sum.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_11037.main := by
  intro w Z hw hZ11 hoff hrec
  have hpos : ∀ n m, 1 ≤ m → m ≤ n → 0 < Z n m := by
    intro n
    induction n with
    | zero =>
      intro m h1 h2
      omega
    | succ n ihn =>
      intro m
      induction m with
      | zero =>
        intro h1 _
        omega
      | succ m ihm =>
        intro _ h2
        by_cases h11 : n = 0 ∧ m = 0
        · obtain ⟨rfl, rfl⟩ := h11
          exact hZ11
        · have hr := hrec (n + 1) (m + 1) (by omega) h2 (fun h => by
            have h' := Prod.mk.inj h
            exact h11 ⟨by omega, by omega⟩)
          rw [Nat.add_sub_cancel, Nat.add_sub_cancel] at hr
          rw [hr]
          apply mul_pos (hw _ _)
          by_cases hm : m = 0
          · have h3 : Z (n + 1) m = 0 := hoff _ _ (by omega)
            have h4 : 0 < Z n (m + 1) := ihn (m + 1) (by omega) (by omega)
            linarith
          · have h3 : 0 < Z (n + 1) m := ihm (by omega) (by omega)
            have h4 : 0 ≤ Z n (m + 1) := by
              by_cases hmn : m + 1 ≤ n
              · exact (ihn (m + 1) (by omega) hmn).le
              · exact (hoff n (m + 1) (by omega)).ge
            linarith
  have hinc : ∀ n m, 2 ≤ m → m < n →
      OMA.S_arxiv_2203_11037.U Z n m = w n m * (1 + OMA.S_arxiv_2203_11037.U Z n (m - 1)
        / OMA.S_arxiv_2203_11037.V Z (n - 1) m) ∧
      OMA.S_arxiv_2203_11037.V Z n m = w n m * (1 + OMA.S_arxiv_2203_11037.V Z (n - 1) m
        / OMA.S_arxiv_2203_11037.U Z n (m - 1)) := by
    intro n m hm hmn
    have ha : 0 < Z (n - 1) m := hpos _ _ (by omega) (by omega)
    have hb : 0 < Z n (m - 1) := hpos _ _ (by omega) (by omega)
    have hc : 0 < Z (n - 1) (m - 1) := hpos _ _ (by omega) (by omega)
    have hz : Z n m = w n m * (Z (n - 1) m + Z n (m - 1)) :=
      hrec n m (by omega) (by omega) (fun h => by
        have h' := Prod.mk.inj h
        omega)
    unfold OMA.S_arxiv_2203_11037.U OMA.S_arxiv_2203_11037.V
    constructor
    · rw [div_div_div_cancel_right₀ hc.ne', hz, mul_div_assoc, add_div, div_self ha.ne']
    · rw [div_div_div_cancel_right₀ hc.ne', hz, mul_div_assoc, add_comm (Z (n - 1) m), add_div,
        div_self hb.ne']
  have hA : ∀ j : ℕ, Z (j + 2) 1 = Z 2 1 * ∏ i ∈ Finset.Icc 3 (j + 2), w i 1 := by
    intro j
    induction j with
    | zero =>
      show Z 2 1 = Z 2 1 * ∏ i ∈ Finset.Icc 3 2, w i 1
      rw [show Finset.Icc 3 2 = (∅ : Finset ℕ) from by decide, Finset.prod_empty, mul_one]
    | succ j ih =>
      show Z (j + 2 + 1) 1 = Z 2 1 * ∏ i ∈ Finset.Icc 3 (j + 2 + 1), w i 1
      have hr := hrec (j + 2 + 1) 1 le_rfl (by omega) (fun h => by
        have h' := Prod.mk.inj h
        omega)
      have e2 : Z (j + 2 + 1) (1 - 1) = 0 := hoff _ _ (by omega)
      rw [Nat.add_sub_cancel, e2, add_zero, ih] at hr
      rw [Finset.prod_Icc_succ_top (by omega : 3 ≤ j + 2 + 1), hr]
      ring
  have h22 : Z 2 2 = w 2 2 * Z 2 1 := by
    have hr := hrec 2 2 (by norm_num) le_rfl (by decide)
    have e1 : Z (2 - 1) 2 = 0 := hoff _ _ (by omega)
    have e2 : Z 2 (2 - 1) = Z 2 1 := rfl
    rw [e1, e2, zero_add] at hr
    exact hr
  have hT : ∀ k : ℕ, Z (k + 2) 2 = Z 2 1 * ∑ l ∈ Finset.Icc 2 (k + 2),
      (∏ i ∈ Finset.Icc 3 l, w i 1) * ∏ j ∈ Finset.Icc l (k + 2), w j 2 := by
    intro k
    induction k with
    | zero =>
      show Z 2 2 = Z 2 1 * ∑ l ∈ Finset.Icc 2 2,
        (∏ i ∈ Finset.Icc 3 l, w i 1) * ∏ j ∈ Finset.Icc l 2, w j 2
      rw [Finset.Icc_self, Finset.sum_singleton, Finset.Icc_self, Finset.prod_singleton,
        show Finset.Icc 3 2 = (∅ : Finset ℕ) from by decide, Finset.prod_empty, one_mul, h22]
      ring
    | succ k ih =>
      show Z (k + 2 + 1) 2 = Z 2 1 * ∑ l ∈ Finset.Icc 2 (k + 2 + 1),
        (∏ i ∈ Finset.Icc 3 l, w i 1) * ∏ j ∈ Finset.Icc l (k + 2 + 1), w j 2
      have hterm : ∀ l ∈ Finset.Icc 2 (k + 2),
          (∏ i ∈ Finset.Icc 3 l, w i 1) * ∏ j ∈ Finset.Icc l (k + 2 + 1), w j 2
          = (∏ i ∈ Finset.Icc 3 l, w i 1) * (∏ j ∈ Finset.Icc l (k + 2), w j 2)
            * w (k + 2 + 1) 2 := by
        intro l hl
        have hl2 := (Finset.mem_Icc.mp hl).2
        rw [Finset.prod_Icc_succ_top (by omega : l ≤ k + 2 + 1), mul_assoc]
      have hsum : ∑ l ∈ Finset.Icc 2 (k + 2 + 1),
          (∏ i ∈ Finset.Icc 3 l, w i 1) * ∏ j ∈ Finset.Icc l (k + 2 + 1), w j 2
          = (∑ l ∈ Finset.Icc 2 (k + 2),
              (∏ i ∈ Finset.Icc 3 l, w i 1) * ∏ j ∈ Finset.Icc l (k + 2), w j 2)
              * w (k + 2 + 1) 2
            + (∏ i ∈ Finset.Icc 3 (k + 2 + 1), w i 1) * w (k + 2 + 1) 2 := by
        rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 2 + 1), Finset.Icc_self,
          Finset.prod_singleton, Finset.sum_mul, Finset.sum_congr rfl hterm]
      have hA' : Z (k + 2 + 1) 1 = Z 2 1 * ∏ i ∈ Finset.Icc 3 (k + 2 + 1), w i 1 := hA (k + 1)
      have hr := hrec (k + 2 + 1) 2 (by norm_num) (by omega) (fun h => by
        have h' := Prod.mk.inj h
        omega)
      have e2 : Z (k + 2 + 1) (2 - 1) = Z (k + 2 + 1) 1 := rfl
      rw [Nat.add_sub_cancel, e2, ih, hA'] at hr
      rw [hsum, hr]
      ring
  have hZ21 : 0 < Z 2 1 := hpos 2 1 le_rfl (by norm_num)
  refine ⟨hpos, hinc, fun k => ?_⟩
  rw [Nat.add_comm 2 k, hT k, h22, mul_comm (w 2 2) (Z 2 1), mul_div_mul_left _ _ hZ21.ne']
  ring
