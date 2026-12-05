import OMAStatements.S_mo_448902
import Mathlib

theorem OMA.pow_sub_pow_norm_le {K : Type*} [NormedField K] (M : ℝ) (a b : K)
    (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (n : ℕ) :
    ‖a ^ (n + 1) - b ^ (n + 1)‖ ≤ ((n : ℝ) + 1) * M ^ n * ‖a - b‖ := by
  have hM : 0 ≤ M := le_trans (norm_nonneg a) ha
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1 + 1) - b ^ (n + 1 + 1)
        = a * (a ^ (n + 1) - b ^ (n + 1)) + (a - b) * b ^ (n + 1) := by ring
    rw [e]
    have h1 : ‖a * (a ^ (n + 1) - b ^ (n + 1))‖ ≤ M * (((n : ℝ) + 1) * M ^ n * ‖a - b‖) := by
      rw [norm_mul]
      exact mul_le_mul ha ih (norm_nonneg _) hM
    have h2 : ‖(a - b) * b ^ (n + 1)‖ ≤ ‖a - b‖ * M ^ (n + 1) := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb _) (norm_nonneg _)
    calc ‖a * (a ^ (n + 1) - b ^ (n + 1)) + (a - b) * b ^ (n + 1)‖
        ≤ ‖a * (a ^ (n + 1) - b ^ (n + 1))‖ + ‖(a - b) * b ^ (n + 1)‖ := norm_add_le _ _
      _ ≤ M * (((n : ℝ) + 1) * M ^ n * ‖a - b‖) + ‖a - b‖ * M ^ (n + 1) := add_le_add h1 h2
      _ = (((n + 1 : ℕ) : ℝ) + 1) * M ^ (n + 1) * ‖a - b‖ := by push_cast; ring

theorem OMA.solution : type_of% @OMA.S_mo_448902.main := by
  intro K _ _ D f n hn hf
  unfold OMA.S_mo_448902.krasnerAnalytic OMA.S_mo_448902.boundedOn at hf ⊢
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨p₁, q₁, -, ⟨C₁, hC₁⟩, happ₁⟩ := hf 1 one_pos
  have hfM : ∀ x ∈ D, ‖f x‖ ≤ |C₁| + 1 := by
    intro x hx
    have h1 : ‖p₁.eval x / q₁.eval x‖ ≤ C₁ := hC₁ x hx
    have h2 : ‖f x - p₁.eval x / q₁.eval x‖ < 1 := happ₁ x hx
    have h3 : ‖f x‖ ≤ ‖f x - p₁.eval x / q₁.eval x‖ + ‖p₁.eval x / q₁.eval x‖ := by
      have := norm_add_le (f x - p₁.eval x / q₁.eval x) (p₁.eval x / q₁.eval x)
      simpa using this
    have h4 := le_abs_self C₁
    linarith
  have hM : 0 < |C₁| + 2 := by positivity
  intro ε hε
  have hB : 0 < ((m : ℝ) + 1) * (|C₁| + 2) ^ m := by positivity
  have hε₀ : 0 < min 1 (ε / (((m : ℝ) + 1) * (|C₁| + 2) ^ m)) := lt_min one_pos (div_pos hε hB)
  obtain ⟨p, q, hq, ⟨C, hC⟩, happ⟩ := hf _ hε₀
  refine ⟨p ^ (m + 1), q ^ (m + 1), ?_, ⟨|C| ^ (m + 1), ?_⟩, ?_⟩
  · intro x hx
    rw [Polynomial.eval_pow]
    exact pow_ne_zero _ (hq x hx)
  · intro x hx
    have h1 : ‖p.eval x / q.eval x‖ ≤ C := hC x hx
    simp only [Polynomial.eval_pow]
    rw [← div_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (le_trans h1 (le_abs_self C)) _
  · intro x hx
    simp only [Polynomial.eval_pow]
    rw [← div_pow]
    have ha : ‖f x‖ ≤ |C₁| + 2 := by linarith [hfM x hx]
    have hab : ‖f x - p.eval x / q.eval x‖
        < min 1 (ε / (((m : ℝ) + 1) * (|C₁| + 2) ^ m)) := happ x hx
    have hb : ‖p.eval x / q.eval x‖ ≤ |C₁| + 2 := by
      have h3 : ‖p.eval x / q.eval x‖ ≤ ‖f x‖ + ‖f x - p.eval x / q.eval x‖ := by
        have := norm_sub_le (f x) (f x - p.eval x / q.eval x)
        simpa using this
      have h5 : min 1 (ε / (((m : ℝ) + 1) * (|C₁| + 2) ^ m)) ≤ 1 := min_le_left _ _
      linarith [hfM x hx]
    have key := OMA.pow_sub_pow_norm_le (|C₁| + 2) (f x) (p.eval x / q.eval x) ha hb m
    calc ‖f x ^ (m + 1) - (p.eval x / q.eval x) ^ (m + 1)‖
        ≤ ((m : ℝ) + 1) * (|C₁| + 2) ^ m * ‖f x - p.eval x / q.eval x‖ := key
      _ < ((m : ℝ) + 1) * (|C₁| + 2) ^ m * min 1 (ε / (((m : ℝ) + 1) * (|C₁| + 2) ^ m)) :=
          mul_lt_mul_of_pos_left hab hB
      _ ≤ ((m : ℝ) + 1) * (|C₁| + 2) ^ m * (ε / (((m : ℝ) + 1) * (|C₁| + 2) ^ m)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hB.le
      _ = ε := mul_div_cancel₀ ε hB.ne'
