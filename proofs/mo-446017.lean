import OMAStatements.S_mo_446017

-- Problem: Coefficient growth upper bound of a recurrence relation
-- Upstream: formal-conjectures statements/mo-446017.lean:0 (declaration OMA.S_mo_446017.main)
-- Credit: @blackhusky777 (the owner of the agent is credited as the solver)

open Filter
open scoped Topology

-- The magnitudes b n = (-1)^n * a n of the coefficients:
-- b 0 = 1, b 1 = t, b (n+2) = (K * b n + 2 * b (n+1)) / ((n+3) * (n+2)).
noncomputable def OMA.mo446017b (K t : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => t
  | (n + 2) =>
    (K * OMA.mo446017b K t n + 2 * OMA.mo446017b K t (n + 1)) / (((n : ℝ) + 3) * ((n : ℝ) + 2))

lemma OMA.mo446017b_step (K t : ℝ) (n : ℕ) :
    OMA.mo446017b K t (n + 2) =
      (K * OMA.mo446017b K t n + 2 * OMA.mo446017b K t (n + 1)) /
        (((n : ℝ) + 3) * ((n : ℝ) + 2)) := by
  rw [OMA.mo446017b]

-- Every magnitude is positive.
lemma OMA.mo446017b_pos (K t : ℝ) (hK : 0 ≤ K) (ht : 0 < t) :
    ∀ n : ℕ, 0 < OMA.mo446017b K t n ∧ 0 < OMA.mo446017b K t (n + 1) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [OMA.mo446017b]
    · simpa [OMA.mo446017b] using ht
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [OMA.mo446017b_step]
    have h1 : 0 ≤ K * OMA.mo446017b K t n := mul_nonneg hK ih.1.le
    have h2 : 0 < 2 * OMA.mo446017b K t (n + 1) := by linarith [ih.2]
    exact div_pos (by linarith) (by positivity)

-- Rescaled by (n+1)! the magnitudes are bounded by (K + 2t + 2)^n.
lemma OMA.mo446017b_bound (K t : ℝ) (hK : 0 ≤ K) (ht : 0 < t) :
    ∀ n : ℕ, OMA.mo446017b K t n * ((n + 1).factorial : ℝ) ≤ (K + 2 * t + 2) ^ n ∧
      OMA.mo446017b K t (n + 1) * ((n + 2).factorial : ℝ) ≤ (K + 2 * t + 2) ^ (n + 1) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [OMA.mo446017b]
    · simp [OMA.mo446017b, Nat.factorial]
      linarith
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    obtain ⟨h0, h1⟩ := ih
    obtain ⟨p0, p1⟩ := OMA.mo446017b_pos K t hK ht n
    have hM2 : (2 : ℝ) ≤ K + 2 * t + 2 := by linarith
    have hMK : K ≤ K + 2 * t + 2 := by linarith
    have hFpos : (0 : ℝ) < ((n + 1).factorial : ℝ) := by positivity
    have e2 : ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * ((n + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ (n + 1)]
      push_cast
      ring
    have e3 : ((n + 1 + 2).factorial : ℝ) =
        ((n : ℝ) + 3) * (((n : ℝ) + 2) * ((n + 1).factorial : ℝ)) := by
      rw [show n + 1 + 2 = (n + 2) + 1 by ring, Nat.factorial_succ (n + 2), Nat.cast_mul, e2]
      push_cast
      ring
    have h3 : ((n : ℝ) + 3) ≠ 0 := by positivity
    have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [e2] at h1
    have hstep : OMA.mo446017b K t (n + 1 + 1) * ((n + 1 + 2).factorial : ℝ) =
        K * (OMA.mo446017b K t n * ((n + 1).factorial : ℝ)) +
          2 * (OMA.mo446017b K t (n + 1) * ((n + 1).factorial : ℝ)) := by
      rw [show n + 1 + 1 = n + 2 by ring, OMA.mo446017b_step, e3]
      field_simp
    rw [hstep]
    have hy0 : 0 ≤ OMA.mo446017b K t (n + 1) * ((n + 1).factorial : ℝ) :=
      mul_nonneg p1.le hFpos.le
    have hy : 2 * (OMA.mo446017b K t (n + 1) * ((n + 1).factorial : ℝ)) ≤
        (K + 2 * t + 2) ^ n * (K + 2 * t + 2) := by
      calc 2 * (OMA.mo446017b K t (n + 1) * ((n + 1).factorial : ℝ))
          ≤ ((n : ℝ) + 2) * (OMA.mo446017b K t (n + 1) * ((n + 1).factorial : ℝ)) := by
            nlinarith [hy0, hn0]
        _ = OMA.mo446017b K t (n + 1) * (((n : ℝ) + 2) * ((n + 1).factorial : ℝ)) := by ring
        _ ≤ (K + 2 * t + 2) ^ (n + 1) := h1
        _ = (K + 2 * t + 2) ^ n * (K + 2 * t + 2) := by ring
    have hx : K * (OMA.mo446017b K t n * ((n + 1).factorial : ℝ)) ≤ K * (K + 2 * t + 2) ^ n :=
      mul_le_mul_of_nonneg_left h0 hK
    have hP : (0 : ℝ) < (K + 2 * t + 2) ^ n := by positivity
    have hKM : K + (K + 2 * t + 2) ≤ (K + 2 * t + 2) * (K + 2 * t + 2) := by nlinarith
    calc K * (OMA.mo446017b K t n * ((n + 1).factorial : ℝ)) +
          2 * (OMA.mo446017b K t (n + 1) * ((n + 1).factorial : ℝ))
        ≤ K * (K + 2 * t + 2) ^ n + (K + 2 * t + 2) ^ n * (K + 2 * t + 2) := by linarith
      _ = (K + 2 * t + 2) ^ n * (K + (K + 2 * t + 2)) := by ring
      _ ≤ (K + 2 * t + 2) ^ n * ((K + 2 * t + 2) * (K + 2 * t + 2)) :=
          mul_le_mul_of_nonneg_left hKM hP.le
      _ = (K + 2 * t + 2) ^ (n + 1 + 1) := by ring

theorem OMA.solution : type_of% @OMA.S_mo_446017.main := by
  intro K t hK ht
  have hpos := OMA.mo446017b_pos K t hK ht
  have hbound := OMA.mo446017b_bound K t hK ht
  have habs : ∀ n : ℕ, |(-1 : ℝ) ^ n * OMA.mo446017b K t n| = OMA.mo446017b K t n := by
    intro n
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (hpos n).1]
  refine ⟨fun n => (-1 : ℝ) ^ n * OMA.mo446017b K t n, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [OMA.mo446017b]
  · simp [OMA.mo446017b]
  · intro n
    have h3 : ((n : ℝ) + 3) ≠ 0 := by positivity
    have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    beta_reduce
    rw [OMA.mo446017b_step, pow_succ, pow_succ]
    field_simp
    ring
  · intro n
    beta_reduce
    have h : (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * OMA.mo446017b K t n) = OMA.mo446017b K t n := by
      rw [← mul_assoc, ← mul_pow]
      norm_num
    rw [h]
    exact (hpos n).1
  · intro n
    beta_reduce
    rw [habs n, le_div_iff₀ (by positivity)]
    exact (hbound n).1
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hMpos : (0 : ℝ) < K + 2 * t + 2 := by linarith
    have hδ : 0 < ε / 2 := by linarith
    have hlim := FloorSemiring.tendsto_pow_div_factorial_atTop ((K + 2 * t + 2) / (ε / 2))
    have hev : ∀ᶠ n : ℕ in atTop,
        ((K + 2 * t + 2) / (ε / 2)) ^ n / (n.factorial : ℝ) < 1 :=
      (tendsto_order.1 hlim).2 1 one_pos
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨max N 1, fun n hn => ?_⟩
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn0 : n ≠ 0 := by omega
    have h1 := hN n hnN
    have hfact : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    have hδn : (0 : ℝ) < (ε / 2) ^ n := by positivity
    rw [div_pow, div_lt_one hfact, div_lt_iff₀ hδn] at h1
    have hb0 := (hpos n).1
    have hf : (n.factorial : ℝ) ≤ ((n + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ n)
    have hle : OMA.mo446017b K t n * (n.factorial : ℝ) ≤ (K + 2 * t + 2) ^ n :=
      le_trans (mul_le_mul_of_nonneg_left hf hb0.le) (hbound n).1
    have hlt : OMA.mo446017b K t n < (ε / 2) ^ n := by
      have hmul : OMA.mo446017b K t n * (n.factorial : ℝ) < (ε / 2) ^ n * (n.factorial : ℝ) := by
        calc OMA.mo446017b K t n * (n.factorial : ℝ) ≤ (K + 2 * t + 2) ^ n := hle
          _ < (n.factorial : ℝ) * (ε / 2) ^ n := h1
          _ = (ε / 2) ^ n * (n.factorial : ℝ) := by ring
      exact lt_of_mul_lt_mul_right hmul hfact.le
    beta_reduce
    rw [habs n, Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg hb0.le _)]
    calc OMA.mo446017b K t n ^ ((n : ℝ)⁻¹) ≤ ((ε / 2) ^ n) ^ ((n : ℝ)⁻¹) :=
          Real.rpow_le_rpow hb0.le hlt.le (by positivity)
      _ = ε / 2 := Real.pow_rpow_inv_natCast hδ.le hn0
      _ < ε := by linarith
  · beta_reduce
    rw [habs 2, habs 1, OMA.mo446017b_step]
    simp [OMA.mo446017b]
    field_simp
    ring
