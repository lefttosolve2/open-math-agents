import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R2
open Finset

theorem OMAdy_tel (J : ℕ) :
    ∑ j ∈ range J, (1 : ℝ) / ((j : ℝ) + 2) ^ 2 ≤ 1 - 1 / ((J : ℝ) + 1) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ]
    have hJ : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
    have key : (1 : ℝ) / ((J : ℝ) + 1) - 1 / ((J : ℝ) + 2) - 1 / ((J : ℝ) + 2) ^ 2
        = 1 / (((J : ℝ) + 1) * ((J : ℝ) + 2) ^ 2) := by
      have h1 : ((J : ℝ) + 1) ≠ 0 := by positivity
      have h2 : ((J : ℝ) + 2) ≠ 0 := by positivity
      first | (field_simp; ring) | field_simp
    have kpos : (0 : ℝ) ≤ 1 / (((J : ℝ) + 1) * ((J : ℝ) + 2) ^ 2) := by positivity
    have e2 : (((J + 1 : ℕ) : ℝ) + 1) = (J : ℝ) + 2 := by push_cast; ring
    rw [e2]
    linarith

theorem OMAdy_main (A : Set ℕ) (C : ℝ)
    (h : ∀ (j : ℕ) (S : Finset ℕ), S ⊆ Icc 1 (2 ^ j) → (S : Set ℕ) ⊆ A →
      (S.card : ℝ) ≤ C * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ 2) :
    Summable (A.indicator (fun x : ℕ => (x : ℝ)⁻¹)) := by
  classical
  have hC : 0 ≤ C := by
    have h0 := h 0 ∅ (empty_subset _) (by simp)
    simpa using h0
  refine summable_of_sum_range_le (c := 2 * C) ?_ ?_
  · intro x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]; positivity
    · rw [Set.indicator_of_notMem hx]
  · intro n
    obtain ⟨U, hUeq⟩ : ∃ U : Finset ℕ,
        U = (range n).filter (fun x => x ∈ A ∧ 1 ≤ x) := ⟨_, rfl⟩
    have e1 : ∑ x ∈ range n, A.indicator (fun x : ℕ => (x : ℝ)⁻¹) x
        ≤ ∑ x ∈ U, (1 : ℝ) / 2 ^ (Nat.log 2 x) := by
      rw [hUeq, sum_filter]
      apply sum_le_sum
      intro x _
      by_cases hx : x ∈ A ∧ 1 ≤ x
      · rw [if_pos hx, Set.indicator_of_mem hx.1]
        have hpow : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 (by omega)
        have hpow' : ((2 : ℝ) ^ Nat.log 2 x) ≤ (x : ℝ) := by exact_mod_cast hpow
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by positivity) hpow'
      · rw [if_neg hx]
        by_cases hxA : x ∈ A
        · have hx0 : x = 0 := by
            by_contra h0
            exact hx ⟨hxA, by omega⟩
          subst hx0
          rw [Set.indicator_of_mem hxA]
          simp
        · rw [Set.indicator_of_notMem hxA]
    have e2 : ∑ x ∈ U, (1 : ℝ) / 2 ^ (Nat.log 2 x)
        = ∑ j ∈ range n, ∑ x ∈ U.filter (fun x => Nat.log 2 x = j),
            (1 : ℝ) / 2 ^ (Nat.log 2 x) := by
      refine (sum_fiberwise_of_maps_to ?_ _).symm
      intro x hx
      rw [hUeq] at hx
      have hxn : x < n := mem_range.1 (mem_filter.1 hx).1
      exact mem_range.2 (lt_of_le_of_lt (Nat.log_le_self 2 x) hxn)
    have e3 : ∀ j ∈ range n,
        ∑ x ∈ U.filter (fun x => Nat.log 2 x = j), (1 : ℝ) / 2 ^ (Nat.log 2 x)
          ≤ 2 * C * (1 / ((j : ℝ) + 2) ^ 2) := by
      intro j _
      have hterm : ∀ x ∈ U.filter (fun x => Nat.log 2 x = j),
          (1 : ℝ) / 2 ^ (Nat.log 2 x) = 1 / 2 ^ j := by
        intro x hx
        rw [(mem_filter.1 hx).2]
      have hc : ∑ x ∈ U.filter (fun x => Nat.log 2 x = j), (1 : ℝ) / 2 ^ (Nat.log 2 x)
          = ((U.filter (fun x => Nat.log 2 x = j)).card : ℝ) * (1 / 2 ^ j) := by
        rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
      have hsub1 : U.filter (fun x => Nat.log 2 x = j) ⊆ Icc 1 (2 ^ (j + 1)) := by
        intro x hx
        obtain ⟨hxU, hxj⟩ := mem_filter.1 hx
        rw [hUeq] at hxU
        have hx1 : 1 ≤ x := ((mem_filter.1 hxU).2).2
        have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) x
        rw [hxj] at hlt
        exact mem_Icc.2 ⟨hx1, hlt.le⟩
      have hsub2 : ((U.filter (fun x => Nat.log 2 x = j) : Finset ℕ) : Set ℕ) ⊆ A := by
        intro x hx
        have hxU := (mem_filter.1 (mem_coe.1 hx)).1
        rw [hUeq] at hxU
        exact ((mem_filter.1 hxU).2).1
      have hS := h (j + 1) _ hsub1 hsub2
      rw [hc]
      have e5 : (((j + 1 : ℕ) : ℝ) + 1) = (j : ℝ) + 2 := by push_cast; ring
      rw [e5] at hS
      have h2j : (0 : ℝ) < 2 ^ j := by positivity
      have h2j' : (2 : ℝ) ^ j ≠ 0 := h2j.ne'
      have hj2 : ((j : ℝ) + 2) ≠ 0 := by positivity
      have hmul := mul_le_mul_of_nonneg_right hS (by positivity : (0 : ℝ) ≤ 1 / 2 ^ j)
      have e6 : C * (2 : ℝ) ^ (j + 1) / ((j : ℝ) + 2) ^ 2 * (1 / 2 ^ j)
          = 2 * C * (1 / ((j : ℝ) + 2) ^ 2) := by
        rw [pow_succ]
        first | (field_simp; ring) | field_simp
      rw [e6] at hmul
      exact hmul
    have e4 : ∑ j ∈ range n, 2 * C * (1 / ((j : ℝ) + 2) ^ 2) ≤ 2 * C := by
      rw [← mul_sum]
      have t := OMAdy_tel n
      have t2 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      have t3 : ∑ j ∈ range n, (1 : ℝ) / ((j : ℝ) + 2) ^ 2 ≤ 1 := by linarith
      calc 2 * C * ∑ j ∈ range n, (1 : ℝ) / ((j : ℝ) + 2) ^ 2 ≤ 2 * C * 1 :=
            mul_le_mul_of_nonneg_left t3 (by linarith)
        _ = 2 * C := mul_one _
    calc ∑ x ∈ range n, A.indicator (fun x : ℕ => (x : ℝ)⁻¹) x
        ≤ ∑ x ∈ U, (1 : ℝ) / 2 ^ (Nat.log 2 x) := e1
      _ = ∑ j ∈ range n, ∑ x ∈ U.filter (fun x => Nat.log 2 x = j),
            (1 : ℝ) / 2 ^ (Nat.log 2 x) := e2
      _ ≤ ∑ j ∈ range n, 2 * C * (1 / ((j : ℝ) + 2) ^ 2) := sum_le_sum e3
      _ ≤ 2 * C := e4

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R2.H2 := by
  intro A C h
  exact OMAdy_main A C h
