import OMAStatements.S_mo_504205
import Mathlib

/-- Alternating sum of a positive strictly increasing sequence, signed by its last index. -/
theorem OMA.mo504205_inc (a : ℕ → ℝ) : ∀ m : ℕ, (∀ i ≤ m, 0 < a i) → (∀ i < m, a i < a (i + 1)) →
    0 < (-1) ^ m * ∑ k ∈ Finset.range (m + 1), (-1) ^ k * a k ∧
      (-1) ^ m * ∑ k ∈ Finset.range (m + 1), (-1) ^ k * a k ≤ a m := by
  intro m
  induction m with
  | zero => intro hp _; simp; exact hp 0 le_rfl
  | succ m ih =>
    intro hp hi
    obtain ⟨h1, h2⟩ := ih (fun i hi' => hp i (by omega)) (fun i hi' => hi i (by omega))
    have h3 := hi m (by omega)
    have e : (-1 : ℝ) ^ (m + 1) * ∑ k ∈ Finset.range (m + 1 + 1), (-1) ^ k * a k =
        a (m + 1) - (-1) ^ m * ∑ k ∈ Finset.range (m + 1), (-1) ^ k * a k := by
      rw [Finset.sum_range_succ, mul_add, pow_succ]
      have hsq : ((-1 : ℝ) ^ m) * ((-1 : ℝ) ^ m) = 1 := by rw [← mul_pow]; simp
      linear_combination (a (m + 1)) * hsq
    rw [e]
    constructor <;> linarith

/-- Alternating sum over `[m, m + L]` of a positive strictly decreasing sequence, signed by `m`. -/
theorem OMA.mo504205_dec (c : ℕ → ℝ) : ∀ L m : ℕ, (∀ i, m ≤ i → i ≤ m + L → 0 < c i) →
    (∀ i, m ≤ i → i < m + L → c (i + 1) < c i) →
    0 < (-1) ^ m * ∑ k ∈ Finset.Ico m (m + L + 1), (-1) ^ k * c k ∧
      (-1) ^ m * ∑ k ∈ Finset.Ico m (m + L + 1), (-1) ^ k * c k ≤ c m := by
  intro L
  induction L with
  | zero =>
    intro m hp _
    have hsq : ((-1 : ℝ) ^ m) * ((-1 : ℝ) ^ m) = 1 := by rw [← mul_pow]; simp
    have h0 := hp m le_rfl (by omega)
    simp
    rw [← mul_assoc, hsq, one_mul]
    exact ⟨h0, le_rfl⟩
  | succ L ih =>
    intro m hp hd
    obtain ⟨h1, h2⟩ := ih (m + 1) (fun i hi hi' => hp i (by omega) (by omega))
      (fun i hi hi' => hd i (by omega) (by omega))
    have h3 := hd m le_rfl (by omega)
    have e : (-1 : ℝ) ^ m * ∑ k ∈ Finset.Ico m (m + (L + 1) + 1), (-1) ^ k * c k =
        c m - (-1) ^ (m + 1) * ∑ k ∈ Finset.Ico (m + 1) (m + 1 + L + 1), (-1) ^ k * c k := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), show m + (L + 1) + 1 = m + 1 + L + 1 by omega,
        mul_add, pow_succ]
      have hsq : ((-1 : ℝ) ^ m) * ((-1 : ℝ) ^ m) = 1 := by rw [← mul_pow]; simp
      linear_combination (c m) * hsq
    rw [e]
    constructor <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_504205.main := by
  intro n x
  unfold OMA.S_mo_504205.P
  by_cases hint : ∃ m ≤ n, x = (m : ℝ)
  · obtain ⟨m, hm, rfl⟩ := hint
    have hmem : m ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
    rw [Finset.sum_eq_single m]
    · apply mul_ne_zero (pow_ne_zero _ (by norm_num))
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      have hjm : j ≠ m := Finset.ne_of_mem_erase hj
      rw [sub_ne_zero]
      exact fun h => hjm (by exact_mod_cast h.symm)
    · intro k _ hkm
      apply mul_eq_zero_of_right
      apply Finset.prod_eq_zero (i := m)
      · exact Finset.mem_erase.2 ⟨fun h => hkm h.symm, hmem⟩
      · simp
    · intro h; exact absurd hmem h
  · push Not at hint
    have hne : ∀ k ∈ Finset.range (n + 1), x - k ≠ 0 := by
      intro k hk
      exact sub_ne_zero.2 (hint k (by simp at hk; omega))
    have hQ : ∏ j ∈ Finset.range (n + 1), (x - j) ≠ 0 := Finset.prod_ne_zero_iff.2 hne
    have hfac : ∑ k ∈ Finset.range (n + 1), (-1) ^ k * ∏ j ∈ (Finset.range (n + 1)).erase k, (x - j) =
        (∏ j ∈ Finset.range (n + 1), (x - j)) *
          ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (1 / (x - k)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have h := Finset.mul_prod_erase (Finset.range (n + 1)) (fun j : ℕ => x - j) hk
      have hk0 := hne k hk
      rw [← h]
      field_simp
    rw [hfac]
    apply mul_ne_zero hQ
    set m := min ⌈x⌉₊ (n + 1) with hmdef
    have hmle : m ≤ n + 1 := min_le_right _ _
    have hlt : ∀ k, k < m → (k : ℝ) < x := by
      intro k hk
      exact Nat.lt_ceil.1 (lt_of_lt_of_le hk (min_le_left _ _))
    have hgt : ∀ k, m ≤ k → k ≤ n → x < (k : ℝ) := by
      intro k hk hkn
      have hc : ⌈x⌉₊ ≤ k := by
        rcases le_total ⌈x⌉₊ (n + 1) with h | h
        · rw [hmdef, min_eq_left h] at hk; exact hk
        · rw [hmdef, min_eq_right h] at hk; omega
      have := Nat.le_ceil x
      have hle : x ≤ k := le_trans this (by exact_mod_cast hc)
      exact lt_of_le_of_ne hle (fun h => hint k hkn h)
    rw [← Finset.sum_range_add_sum_Ico _ hmle]
    have hA : m = 0 ∨ ∃ p, m = p + 1 ∧
        0 < (-1) ^ p * ∑ k ∈ Finset.range m, (-1) ^ k * (1 / (x - k)) := by
      rcases Nat.eq_zero_or_pos m with h | h
      · exact Or.inl h
      · right
        obtain ⟨p, hp⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
        refine ⟨p, hp, ?_⟩
        rw [hp]
        refine (OMA.mo504205_inc (fun k => 1 / (x - k)) p (fun i hi => ?_) (fun i hi => ?_)).1
        · have := hlt i (by omega); apply one_div_pos.2; linarith
        · have h1 := hlt i (by omega); have h2 := hlt (i + 1) (by omega)
          push_cast at h2 ⊢
          apply one_div_lt_one_div_of_lt (by linarith) (by linarith)
    have hB : m = n + 1 ∨
        0 < (-1) ^ m * ∑ k ∈ Finset.Ico m (n + 1), (-1) ^ k * (1 / ((k : ℝ) - x)) := by
      rcases Nat.lt_or_ge m (n + 1) with h | h
      · right
        have := (OMA.mo504205_dec (fun k => 1 / ((k : ℝ) - x)) (n - m) m (fun i hi hi2 => ?_)
          (fun i hi hi2 => ?_)).1
        · rw [show m + (n - m) + 1 = n + 1 by omega] at this; exact this
        · have := hgt i hi (by omega); apply one_div_pos.2; linarith
        · have h1 := hgt i hi (by omega); have h2 := hgt (i + 1) (by omega) (by omega)
          push_cast at h2 ⊢
          apply one_div_lt_one_div_of_lt (by linarith) (by linarith)
      · left; omega
    have hBeq : ∑ k ∈ Finset.Ico m (n + 1), (-1) ^ k * (1 / (x - k)) =
        -∑ k ∈ Finset.Ico m (n + 1), (-1) ^ k * (1 / ((k : ℝ) - x)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      have hk1 : x - k ≠ 0 := hne k (by simp at hk ⊢; omega)
      have hk2 : (k : ℝ) - x ≠ 0 := by intro h; apply hk1; linarith
      field_simp
      ring
    rw [hBeq]
    rcases hA with hA | ⟨p, hp, hA⟩
    · rcases hB with hB | hB
      · omega
      · rw [hA] at hB ⊢
        simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, one_mul] at hB ⊢
        intro h; linarith
    · rcases hB with hB | hB
      · rw [hB, Finset.Ico_self, Finset.sum_empty, neg_zero, add_zero]
        intro h; rw [hB] at hA; rw [h, mul_zero] at hA; exact lt_irrefl 0 hA
      · intro h
        have hsq : ((-1 : ℝ) ^ p) * ((-1 : ℝ) ^ p) = 1 := by rw [← mul_pow]; simp
        rw [hp, pow_succ] at hB
        rw [hp] at hA h
        set A := ∑ k ∈ Finset.range (p + 1), (-1) ^ k * (1 / (x - k))
        set B := ∑ k ∈ Finset.Ico (p + 1) (n + 1), (-1) ^ k * (1 / ((k : ℝ) - x))
        have h0 : (-1) ^ p * (A + -B) = 0 := by rw [h, mul_zero]
        have e : (-1) ^ p * (A + -B) = (-1) ^ p * A + ((-1) ^ p * -1) * B := by ring
        linarith
