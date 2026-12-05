import OMAStatements.S_mo_311533
import Mathlib

theorem stepU_311533 (m : ℕ) :
    Real.log (Stirling.stirlingSeq (m + 1)) - Real.log (Stirling.stirlingSeq (m + 2)) <
      1 / (12 * ((m : ℝ) + 1)) - 1 / (12 * ((m : ℝ) + 2)) := by
  have hS := Stirling.log_stirlingSeq_sdiff_hasSum m
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  set r : ℝ := ((1 : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) + 1)) ^ 2 with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by
    rw [hr, div_pow, one_pow, div_lt_one (by positivity)]
    push_cast
    nlinarith
  have hg0 := ((hasSum_geometric_of_lt_one hr0.le hr1).mul_left r).div_const 3
  have hfun : (fun j : ℕ => r ^ (j + 1) / 3) = (fun i : ℕ => r * r ^ i / 3) := by
    funext j
    ring
  have hg : HasSum (fun j : ℕ => r ^ (j + 1) / 3) (r * (1 - r)⁻¹ / 3) := by
    rw [hfun]
    exact hg0
  have hlt := hasSum_lt (f := fun k : ℕ => (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) + 1) * r ^ (k + 1))
    (g := fun j : ℕ => r ^ (j + 1) / 3) (i := 1) ?_ ?_ hS hg
  · have hA : r * (1 - r)⁻¹ / 3 = 1 / (12 * (((m : ℝ) + 1) * ((m : ℝ) + 2))) := by
      rw [hr]
      push_cast
      rw [div_pow, one_pow]
      have ha : (0 : ℝ) < 2 * ((m : ℝ) + 1) + 1 := by positivity
      have hden : (1 : ℝ) - 1 / (2 * ((m : ℝ) + 1) + 1) ^ 2 =
          4 * (((m : ℝ) + 1) * ((m : ℝ) + 2)) / (2 * ((m : ℝ) + 1) + 1) ^ 2 := by
        field_simp
        ring
      rw [hden]
      have hp : (0 : ℝ) < ((m : ℝ) + 1) * ((m : ℝ) + 2) := by positivity
      field_simp
      ring
    have hB : 1 / (12 * ((m : ℝ) + 1)) - 1 / (12 * ((m : ℝ) + 2)) =
        1 / (12 * (((m : ℝ) + 1) * ((m : ℝ) + 2))) := by
      have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      field_simp
      ring
    rw [hB, ← hA]
    exact hlt
  · intro k
    show (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) + 1) * r ^ (k + 1) ≤ r ^ (k + 1) / 3
    have hk : (3 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) + 1 := by
      push_cast
      linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    have hp : 0 ≤ r ^ (k + 1) := by positivity
    rw [div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_left hp (by norm_num) hk
  · show (1 : ℝ) / (2 * ((1 + 1 : ℕ) : ℝ) + 1) * r ^ (1 + 1) < r ^ (1 + 1) / 3
    have hp : 0 < r ^ (1 + 1) := by positivity
    norm_num
    nlinarith

theorem stepL_311533 (m : ℕ) :
    1 / (12 * ((m : ℝ) + 1) + 1) - 1 / (12 * ((m : ℝ) + 2) + 1) <
      Real.log (Stirling.stirlingSeq (m + 1)) - Real.log (Stirling.stirlingSeq (m + 2)) := by
  have hS := Stirling.log_stirlingSeq_sdiff_hasSum m
  have hle := sum_le_hasSum (Finset.range 2) (fun i _ => by positivity) hS
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hle
  push_cast at hle
  refine lt_of_lt_of_le ?_ hle
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have h2 : 0 < 1 / (2 * ((1 : ℝ) + 1) + 1) * ((1 / (2 * ((m : ℝ) + 1) + 1)) ^ 2) ^ (1 + 1) := by
    positivity
  have h1 : 1 / (12 * ((m : ℝ) + 1) + 1) - 1 / (12 * ((m : ℝ) + 2) + 1) <
      1 / (2 * ((0 : ℝ) + 1) + 1) * ((1 / (2 * ((m : ℝ) + 1) + 1)) ^ 2) ^ (0 + 1) := by
    rw [div_pow, one_pow, pow_one, div_sub_div _ _ (by positivity) (by positivity),
      div_mul_div_comm, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  norm_num at h1 ⊢
  have h3 : 0 < 1 / 5 * (((2 * ((m : ℝ) + 1) + 1) ^ 2) ^ 2)⁻¹ := by positivity
  linarith

theorem bounds_311533 (k : ℕ) :
    1 / (12 * ((k : ℝ) + 1) + 1) < Real.log (Stirling.stirlingSeq (k + 1)) - Real.log (√Real.pi) ∧
      Real.log (Stirling.stirlingSeq (k + 1)) - Real.log (√Real.pi) < 1 / (12 * ((k : ℝ) + 1)) := by
  have hA : Filter.Tendsto (fun j : ℕ => Real.log (Stirling.stirlingSeq (j + 1))) Filter.atTop
      (nhds (Real.log (√Real.pi))) := by
    have h := (Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)).comp
      (Filter.tendsto_add_atTop_nat 1)
    exact h
  have h0a : Filter.Tendsto (fun j : ℕ => 1 / (12 * ((j : ℝ) + 1) + 1)) Filter.atTop (nhds 0) := by
    have : Filter.Tendsto (fun j : ℕ => 12 * ((j : ℝ) + 1) + 1) Filter.atTop Filter.atTop := by
      apply Filter.tendsto_atTop_add_const_right
      apply Filter.Tendsto.const_mul_atTop (by norm_num)
      exact Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    refine this.inv_tendsto_atTop.congr (fun j => ?_)
    simp [one_div]
  have h0b : Filter.Tendsto (fun j : ℕ => 1 / (12 * ((j : ℝ) + 1))) Filter.atTop (nhds 0) := by
    have : Filter.Tendsto (fun j : ℕ => 12 * ((j : ℝ) + 1)) Filter.atTop Filter.atTop := by
      apply Filter.Tendsto.const_mul_atTop (by norm_num)
      exact Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    refine this.inv_tendsto_atTop.congr (fun j => ?_)
    simp only [Pi.inv_apply, one_div]
  have hb : StrictAnti (fun j : ℕ => Real.log (Stirling.stirlingSeq (j + 1)) -
      1 / (12 * ((j : ℝ) + 1) + 1)) := by
    apply strictAnti_nat_of_succ_lt
    intro j
    have := stepL_311533 j
    push_cast
    have e : (j : ℝ) + 1 + 1 = (j : ℝ) + 2 := by ring
    rw [e]
    linarith
  have hc : StrictMono (fun j : ℕ => Real.log (Stirling.stirlingSeq (j + 1)) -
      1 / (12 * ((j : ℝ) + 1))) := by
    apply strictMono_nat_of_lt_succ
    intro j
    have := stepU_311533 j
    push_cast
    have e : (j : ℝ) + 1 + 1 = (j : ℝ) + 2 := by ring
    rw [e]
    linarith
  have tb := hA.sub h0a
  have tc := hA.sub h0b
  rw [sub_zero] at tb tc
  have lb := hb.antitone.le_of_tendsto tb (k + 1)
  have ub := hc.monotone.ge_of_tendsto tc (k + 1)
  have sb := hb (Nat.lt_succ_self k)
  have sc := hc (Nat.lt_succ_self k)
  simp only at lb ub sb sc
  constructor <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_311533.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨hlo, hhi⟩ := bounds_311533 k
  set N : ℝ := ((k + 1 : ℕ) : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; positivity
  have hNk : N = (k : ℝ) + 1 := by rw [hN]; push_cast; ring
  set K : ℝ := √(2 * N) * (N / Real.exp 1) ^ (k + 1) with hK
  have hK0 : 0 < K := by positivity
  have hfac : ((k + 1).factorial : ℝ) = Real.exp (Real.log (Stirling.stirlingSeq (k + 1))) * K := by
    rw [Real.exp_log (Stirling.stirlingSeq'_pos k), Stirling.stirlingSeq, hK]
    field_simp
    rfl
  have hiden : ∀ t : ℝ, √(2 * Real.pi) * N ^ (N + 1 / 2) * Real.exp (-N + t) =
      Real.exp (Real.log (√Real.pi) + t) * K := by
    intro t
    have hsq : √(2 * Real.pi) = √2 * √Real.pi := Real.sqrt_mul (by norm_num) _
    have hsqN : √(2 * N) = √2 * √N := Real.sqrt_mul (by norm_num) _
    have hNN : N ^ N = N ^ (k + 1) := by
      rw [hN]
      exact Real.rpow_natCast _ _
    have hpow : N ^ (N + 1 / 2) = N ^ (k + 1) * √N := by
      rw [Real.rpow_add hN0, Real.sqrt_eq_rpow, hNN]
    have hexpN : Real.exp N = Real.exp 1 ^ (k + 1) := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [Real.exp_add (Real.log _) t, Real.exp_log (by positivity), hK, hsq, hsqN, hpow, div_pow,
      ← hexpN, Real.exp_add, Real.exp_neg]
    have hE : 0 < Real.exp N := Real.exp_pos N
    field_simp
  have hN12 : (12 : ℝ) * N = 12 * ((k : ℝ) + 1) := by rw [hNk]
  rw [hfac, hiden, hiden]
  constructor
  · apply mul_lt_mul_of_pos_right _ hK0
    apply Real.exp_lt_exp.mpr
    rw [hN12]
    linarith
  · apply mul_lt_mul_of_pos_right _ hK0
    apply Real.exp_lt_exp.mpr
    rw [hN12]
    linarith
