import OMAStatements.S_arxiv_2407_18678
import Mathlib

/-- For positive `c` and nonnegative `n` there is a largest `s` with `s^2 * c ≤ n`. -/
theorem OMA.aux_sqrt (c n : ℤ) (hc : 0 < c) (hn : 0 ≤ n) :
    ∃ s : ℕ, (s : ℤ) ^ 2 * c ≤ n ∧ n < ((s : ℤ) + 1) ^ 2 * c := by
  have hq0 : 0 ≤ n / c := Int.ediv_nonneg hn hc.le
  obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le hq0
  have h1 : n / c * c ≤ n := Int.ediv_mul_le n hc.ne'
  have h2 : n < (n / c + 1) * c := Int.lt_ediv_add_one_mul_self n hc
  rw [hq] at h1 h2
  refine ⟨Nat.sqrt q, ?_, ?_⟩
  · have h3 : Nat.sqrt q * Nat.sqrt q ≤ q := Nat.sqrt_le q
    have h3' : ((Nat.sqrt q : ℕ) : ℤ) * ((Nat.sqrt q : ℕ) : ℤ) ≤ (q : ℤ) := by exact_mod_cast h3
    have h5 : ((Nat.sqrt q : ℕ) : ℤ) * ((Nat.sqrt q : ℕ) : ℤ) * c ≤ (q : ℤ) * c :=
      mul_le_mul_of_nonneg_right h3' hc.le
    nlinarith
  · have h4 : q < (Nat.sqrt q + 1) * (Nat.sqrt q + 1) := Nat.lt_succ_sqrt q
    have h4' : (q : ℤ) + 1 ≤ (((Nat.sqrt q : ℕ) : ℤ) + 1) * (((Nat.sqrt q : ℕ) : ℤ) + 1) := by
      exact_mod_cast h4
    have h5 : ((q : ℤ) + 1) * c ≤
        (((Nat.sqrt q : ℕ) : ℤ) + 1) * (((Nat.sqrt q : ℕ) : ℤ) + 1) * c :=
      mul_le_mul_of_nonneg_right h4' hc.le
    nlinarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_18678.main := by
  intro a r ha hr
  have hc : (0 : ℤ) < 4 * a - 1 := by linarith
  have hsq : (0 : ℤ) ≤ (8 * a - 1) ^ 2 := sq_nonneg _
  have hn : (0 : ℤ) ≤ 4 * r := le_trans (mul_nonneg hc.le hsq) hr
  obtain ⟨s, hs1, hs2⟩ := OMA.aux_sqrt (4 * a - 1) (4 * r) hc hn
  have hs0 : (0 : ℤ) ≤ (s : ℤ) := Int.natCast_nonneg s
  have hs3 : 8 * a - 1 ≤ (s : ℤ) := by
    by_contra hlt
    have h5 : (s : ℤ) + 1 ≤ 8 * a - 1 := by omega
    have h6 : ((s : ℤ) + 1) ^ 2 ≤ (8 * a - 1) ^ 2 := by nlinarith
    have h7 : ((s : ℤ) + 1) ^ 2 * (4 * a - 1) ≤ (8 * a - 1) ^ 2 * (4 * a - 1) :=
      mul_le_mul_of_nonneg_right h6 hc.le
    linarith
  have hspos : (0 : ℤ) < (s : ℤ) := by linarith
  refine ⟨s, by exact_mod_cast hspos, ?_, ?_⟩
  · -- `(2 s + 1) (4 a - 1) ≤ s ^ 2` since `s ≥ 8 a - 1`
    have h8 : (s : ℤ) * (8 * a - 1) ≤ (s : ℤ) * (s : ℤ) :=
      mul_le_mul_of_nonneg_left hs3 hs0
    have h9 : ((s : ℤ) + 1) ^ 2 * (4 * a - 1) ≤ 4 * ((s : ℤ) ^ 2 * a) := by nlinarith
    have h10 : 4 * r < 4 * ((s : ℤ) ^ 2 * a) := lt_of_lt_of_le hs2 h9
    have h11 : 4 * (s : ℤ) ^ 2 * a = 4 * ((s : ℤ) ^ 2 * a) := by ring
    rw [h11]
    generalize (s : ℤ) ^ 2 * a = t at h10
    omega
  · have h12 : 4 * (s : ℤ) ^ 2 * a - (s : ℤ) ^ 2 = (s : ℤ) ^ 2 * (4 * a - 1) := by ring
    rw [h12]
    exact hs1
