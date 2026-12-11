import OMAStatements.S_arxiv_2507_22011
import Mathlib

theorem qP_succ (q : ℝ) (k : ℕ) :
    OMA.S_arxiv_2507_22011.qPoch q (k + 1) = OMA.S_arxiv_2507_22011.qPoch q k * (1 - q ^ (k + 1)) := by
  unfold OMA.S_arxiv_2507_22011.qPoch; rw [Finset.prod_range_succ]

theorem qP_pos (q : ℝ) (h0 : 0 < q) (h1 : q < 1) (k : ℕ) : 0 < OMA.S_arxiv_2507_22011.qPoch q k := by
  unfold OMA.S_arxiv_2507_22011.qPoch
  apply Finset.prod_pos
  intro r _
  have : q ^ (r + 1) < 1 := pow_lt_one₀ h0.le h1 (by omega)
  linarith

theorem ch2 (a : ℕ) : 2 * a.choose 2 + a = a * a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith [ih]

theorem hc (b : ℕ) : (b + 1).choose 2 = b.choose 2 + b := by
  have := ch2 b; have := ch2 (b + 1); nlinarith

theorem cauchyQ (q : ℝ) (h0 : 0 < q) (h1 : q < 1) : ∀ (N : ℕ) (x : ℝ),
    ∑ b ∈ Finset.range (N + 1), (-1) ^ b * q ^ (b.choose 2) * x ^ b /
      (OMA.S_arxiv_2507_22011.qPoch q b * OMA.S_arxiv_2507_22011.qPoch q (N - b)) =
    (∏ r ∈ Finset.range N, (1 - x * q ^ r)) / OMA.S_arxiv_2507_22011.qPoch q N := by
  have hP := qP_pos q h0 h1
  have hne : ∀ k : ℕ, 1 - q ^ (k + 1) ≠ 0 := by
    intro k; have : q ^ (k + 1) < 1 := pow_lt_one₀ h0.le h1 (by omega); linarith
  intro N
  induction N with
  | zero => intro x; simp [OMA.S_arxiv_2507_22011.qPoch]
  | succ N ih =>
    intro x
    set P := OMA.S_arxiv_2507_22011.qPoch q with hPdef
    have hPs : ∀ k, P (k + 1) = P k * (1 - q ^ (k + 1)) := fun k => qP_succ q k
    have hkey : (∑ b ∈ Finset.range (N + 1 + 1), (-1) ^ b * q ^ (b.choose 2) * x ^ b /
        (P b * P (N + 1 - b))) * (1 - q ^ (N + 1)) =
        (1 - x) * ∑ b ∈ Finset.range (N + 1), (-1) ^ b * q ^ (b.choose 2) * (q * x) ^ b /
        (P b * P (N - b)) := by
      rw [Finset.sum_mul, sub_mul, one_mul, Finset.mul_sum]
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      rw [Finset.sum_range_succ' (fun b => (-1) ^ b * q ^ (b.choose 2) * (q * x) ^ b / (P b * P (N - b)))]
      rw [Finset.sum_range_succ (fun b => x * ((-1) ^ b * q ^ (b.choose 2) * (q * x) ^ b / (P b * P (N - b))))]
      have hmid : ∀ b ∈ Finset.range N,
          (-1) ^ (b + 1) * q ^ ((b + 1).choose 2) * x ^ (b + 1) / (P (b + 1) * P (N + 1 - (b + 1))) * (1 - q ^ (N + 1))
          = (-1) ^ (b + 1) * q ^ ((b + 1).choose 2) * (q * x) ^ (b + 1) / (P (b + 1) * P (N - (b + 1)))
            - x * ((-1) ^ b * q ^ (b.choose 2) * (q * x) ^ b / (P b * P (N - b))) := by
        intro b hb
        have hb' := Finset.mem_range.mp hb
        obtain ⟨e, rfl⟩ : ∃ e, N = b + 1 + e := ⟨N - b - 1, by omega⟩
        rw [show b + 1 + e + 1 - (b + 1) = e + 1 by omega, show b + 1 + e - (b + 1) = e by omega,
          show b + 1 + e - b = e + 1 by omega, hc b, hPs b, hPs e]
        have := hP b; have := hP e; have := hne b; have := hne e
        field_simp
        ring
      rw [Finset.sum_congr rfl hmid, Finset.sum_sub_distrib]
      have e0 : N + 1 - 0 = N + 1 := rfl
      have e1 : N + 1 - (N + 1) = 0 := by omega
      have e2 : N - N = 0 := by omega
      simp only [Nat.sub_zero, e1, e2, hc]
      rw [hPs N]
      have := hP N; have := hne N
      have hP0 : P 0 = 1 := by simp [hPdef, OMA.S_arxiv_2507_22011.qPoch]
      rw [hP0]
      field_simp
      ring
    have hih := ih (q * x)
    have hprod : ∏ r ∈ Finset.range (N + 1), (1 - x * q ^ r) = (1 - x) * ∏ r ∈ Finset.range N, (1 - q * x * q ^ r) := by
      rw [Finset.prod_range_succ']
      simp only [pow_zero, mul_one, pow_succ]
      rw [mul_comm]
      congr 1
      apply Finset.prod_congr rfl; intro r _; ring
    rw [hprod, hPs N]
    have := hP N; have := hne N
    rw [eq_div_iff (by positivity)] at hih
    have hc1 : (1 - q ^ (N + 1)) ≠ 0 := hne N
    rw [← hih, eq_div_iff (mul_ne_zero (ne_of_gt (hP N)) hc1)]
    linear_combination (P N) * hkey

theorem zexp (a b : ℕ) : (((a:ℤ) - b) ^ 2 + a + b) / 2 =
    ((a.choose 2 + a + b.choose 2 + b : ℕ) : ℤ) - ((a * b : ℕ) : ℤ) := by
  have h1' : (2 * (a.choose 2 : ℤ) + a) = a * a := by exact_mod_cast ch2 a
  have h2' : (2 * (b.choose 2 : ℤ) + b) = b * b := by exact_mod_cast ch2 b
  have : ((a:ℤ) - b) ^ 2 + a + b = 2 * (((a.choose 2 + a + b.choose 2 + b : ℕ) : ℤ) - ((a * b : ℕ) : ℤ)) := by
    push_cast
    linarith
  rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_22011.main := by
  intro N q h0 h1
  have hP := qP_pos q h0 h1
  have hq0 : q ≠ 0 := h0.ne'
  set P := OMA.S_arxiv_2507_22011.qPoch q with hPdef
  have hterm : ∀ a ∈ Finset.range (N + 1), ∀ b ∈ Finset.range (N + 1),
      (-1) ^ (a + b) * q ^ ((((a : ℤ) - b) ^ 2 + a + b) / 2) / (P (N - a) * P a * P (N - b) * P b)
      = ((-1) ^ a * q ^ (a.choose 2) * q ^ a / (P a * P (N - a))) *
        ((-1) ^ b * q ^ (b.choose 2) * (q / q ^ a) ^ b / (P b * P (N - b))) := by
    intro a _ b _
    rw [zexp, zpow_sub₀ hq0, zpow_natCast, zpow_natCast, pow_add, pow_add, pow_add, pow_mul, div_pow, pow_add]
    have := hP a; have := hP b; have := hP (N - a); have := hP (N - b)
    have : q ^ a ≠ 0 := pow_ne_zero _ hq0
    field_simp
  rw [Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (hterm a ha))]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_eq_single 0]
  · rw [cauchyQ q h0 h1 N (q / q ^ 0)]
    have hprod : ∏ r ∈ Finset.range N, (1 - q / q ^ 0 * q ^ r) = P N := by
      rw [hPdef]; unfold OMA.S_arxiv_2507_22011.qPoch
      apply Finset.prod_congr rfl; intro r _; rw [pow_zero, div_one, pow_succ]; ring
    rw [hprod]
    have := hP N
    have hP0 : P 0 = 1 := by simp [hPdef, OMA.S_arxiv_2507_22011.qPoch]
    simp only [pow_zero, Nat.choose_zero_succ, Nat.sub_zero, hP0]
    field_simp
    exact div_self (ne_of_gt (hP N))
  · intro a ha ha0
    have ha' := Finset.mem_range.mp ha
    rw [cauchyQ q h0 h1 N (q / q ^ a)]
    rw [Finset.prod_eq_zero (i := a - 1) (Finset.mem_range.mpr (by omega))]
    · simp
    · have : q * q ^ (a - 1) = q ^ a := by rw [← pow_succ']; congr 1; omega
      field_simp
      rw [this]; ring
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
