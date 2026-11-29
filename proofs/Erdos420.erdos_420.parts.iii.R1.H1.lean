import OMAReductions.R_Erdos420_erdos_420_parts_iii_R1

-- Credit: @Oceanswave
/-! Prime-factorization formula for `σ 0 m.factorial`, `g n = ⌊f n⌋₊` reduction, and rational-interval
closure bridge (`Erdos420.erdos_420.parts.iii.R1.H1`). -/

open Filter Metric
open scoped ArithmeticFunction.sigma

private lemma sigma_zero_factorial_eq_prod (m : ℕ) :
    σ 0 m.factorial =
    ∏ p ∈ (Finset.Icc 1 m).filter Nat.Prime, (m.factorial.factorization p + 1) := by
  have hm0 : m.factorial ≠ 0 := Nat.factorial_ne_zero m
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm0]
  have hpf : m.factorial.primeFactors = (Finset.Icc 1 m).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_Icc, ne_eq, hm0,
      not_false_eq_true, and_true]
    constructor
    · rintro ⟨hp, hdvd⟩
      exact ⟨⟨hp.one_le, (hp.dvd_factorial).mp hdvd⟩, hp⟩
    · rintro ⟨⟨_, hpm⟩, hp⟩
      exact ⟨hp, (hp.dvd_factorial).mpr hpm⟩
  rw [hpf]
  refine Finset.prod_congr rfl fun p _ => ?_
  simp

theorem OMA.solution : OMA.R_Erdos420_erdos_420_parts_iii_R1.H1 := by
  intro h2 f hf_mono hf_log hf_tend x hx
  let g : ℕ → ℕ := fun n => ⌊f n⌋₊
  have hg0 : g 0 = 0 := by
    have h0 : f 0 ≤ 0 := by simpa using hf_log 0
    exact Nat.floor_eq_zero.mpr (by linarith)
  have hg_mono : Monotone g := fun i j hij => Nat.floor_mono (hf_mono hij)
  have hg_exp : ∀ n : ℕ, 1 ≤ n → Real.exp (g n : ℝ) ≤ (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    by_cases hfn : 0 ≤ f n
    · have hle : (g n : ℝ) ≤ Real.log (n : ℝ) := (Nat.floor_le hfn).trans (hf_log n)
      calc
        Real.exp (g n : ℝ) ≤ Real.exp (Real.log (n : ℝ)) := Real.exp_le_exp.mpr hle
        _ = (n : ℝ) := Real.exp_log hn_pos
    · have hzero : g n = 0 := Nat.floor_eq_zero.mpr (by linarith)
      rw [hzero, Nat.cast_zero, Real.exp_zero]
      exact_mod_cast hn
  have hg_unb : ∀ M : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → M ≤ g n := by
    intro M
    rw [tendsto_atTop_atTop] at hf_tend
    obtain ⟨N, hN⟩ := hf_tend (M : ℝ)
    exact ⟨N, fun n hn => Nat.le_floor (hN n hn)⟩
  have hdense := h2 g hg0 hg_mono hg_exp hg_unb
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hx1 : (1 : ℝ) < x := hx
  let lo : ℝ := max 1 (x - ε / 2)
  let hi : ℝ := x + ε / 2
  have hlo_ge1 : (1 : ℝ) ≤ lo := le_max_left _ _
  have hlo_lt_hi : lo < hi := by
    dsimp only [lo, hi]
    exact max_lt (by linarith) (by linarith)
  obtain ⟨q, hq_pos_r⟩ := exists_nat_gt (2 / (hi - lo))
  have hq_pos : 0 < q := by
    have h1 : (0 : ℝ) < 2 / (hi - lo) := by
      have : 0 < hi - lo := by linarith
      positivity
    have : (0 : ℝ) < (q : ℝ) := h1.trans hq_pos_r
    exact_mod_cast this
  have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hgap : (2 : ℝ) < (q : ℝ) * (hi - lo) := by
    have hhl : (0 : ℝ) < hi - lo := by linarith
    have := (div_lt_iff₀ hhl).mp hq_pos_r
    linarith
  let a : ℕ := ⌊lo * (q : ℝ)⌋₊ + 1
  let c : ℕ := a + 1
  have ha_ge_q : q ≤ a := by
    have h1 : (q : ℝ) ≤ lo * (q : ℝ) := by nlinarith
    have h2' : q ≤ ⌊lo * (q : ℝ)⌋₊ := Nat.le_floor h1
    omega
  have hlo_lt_aq : lo < (a : ℝ) / (q : ℝ) := by
    rw [lt_div_iff₀ hq_r]
    have hlt := Nat.lt_floor_add_one (lo * (q : ℝ))
    have : (a : ℝ) = (⌊lo * (q : ℝ)⌋₊ : ℝ) + 1 := by simp [a]
    linarith
  have hcq_lt_hi : (c : ℝ) / (q : ℝ) < hi := by
    rw [div_lt_iff₀ hq_r]
    have hnonneg : 0 ≤ lo * (q : ℝ) := by positivity
    have hle : (⌊lo * (q : ℝ)⌋₊ : ℝ) ≤ lo * (q : ℝ) := Nat.floor_le hnonneg
    have : (c : ℝ) = (⌊lo * (q : ℝ)⌋₊ : ℝ) + 2 := by simp [c, a]; ring
    linarith
  have hac_lt : a * q < c * q := Nat.mul_lt_mul_of_pos_right (by omega : a < c) hq_pos
  obtain ⟨n, hlt1, hlt2⟩ := hdense a q c q hq_pos hq_pos ha_ge_q hac_lt
  rw [← sigma_zero_factorial_eq_prod n, ← sigma_zero_factorial_eq_prod (n + g n)] at hlt1 hlt2
  refine ⟨Erdos420.F f n, ⟨n, rfl⟩, ?_⟩
  have hden_pos : (0 : ℝ) < (σ 0 n.factorial : ℝ) := by
    exact_mod_cast ArithmeticFunction.sigma_pos 0 _ (Nat.factorial_ne_zero n)
  have hF_gt : (a : ℝ) / (q : ℝ) < Erdos420.F f n := by
    unfold Erdos420.F
    change (a : ℝ) / (q : ℝ) < (σ 0 (n + g n).factorial : ℝ) / (σ 0 n.factorial : ℝ)
    rw [div_lt_div_iff₀ hq_r hden_pos]
    have h1 : (a : ℝ) * (σ 0 n.factorial : ℝ) < (q : ℝ) * (σ 0 (n + g n).factorial : ℝ) := by
      exact_mod_cast hlt1
    linarith
  have hF_lt : Erdos420.F f n < (c : ℝ) / (q : ℝ) := by
    unfold Erdos420.F
    change (σ 0 (n + g n).factorial : ℝ) / (σ 0 n.factorial : ℝ) < (c : ℝ) / (q : ℝ)
    rw [div_lt_div_iff₀ hden_pos hq_r]
    have h2' : (q : ℝ) * (σ 0 (n + g n).factorial : ℝ) < (c : ℝ) * (σ 0 n.factorial : ℝ) := by
      exact_mod_cast hlt2
    linarith
  have hlo_ge_x : x - ε / 2 ≤ lo := le_max_right _ _
  have hhi_eq : hi = x + ε / 2 := rfl
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith
