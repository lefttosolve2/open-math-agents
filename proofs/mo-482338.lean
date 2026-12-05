import OMAStatements.S_mo_482338
open OMA.S_mo_482338
namespace OMAAux_S_mo_482338

theorem main_aux : ∀ x : ℝ,
    ((∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ), 0 < q → ∀ a : ℤ,
        c ≤ (q : ℝ) ^ 2 * |x - (a : ℝ) / q|) →
      Summable (fun n => |term x n|)) ∧
    (Liouville x → ¬ Summable (term x))  := by
  intro x
  constructor
  · rintro ⟨c, hc, h⟩
    have key : ∀ n : ℕ, |term x n| ≤ (1/(2*c)) * (1/(n:ℝ)^2) := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [term]
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      set a := round ((n:ℝ) * x) with ha
      set t := (n:ℝ) * x - a with ht
      have ht2 : |t| ≤ 1/2 := abs_sub_round _
      have h1 := h n hn a
      have h2 : c ≤ n * |t| := by
        have e : x - (a:ℝ)/n = t / n := by rw [ht]; field_simp
        rw [e, abs_div, abs_of_pos hn'] at h1
        have e2 : (n:ℝ)^2 * (|t| / n) = n * |t| := by field_simp
        rwa [e2] at h1
      have h3 : 2 * |t| ≤ |Real.sin (n * Real.pi * x)| := by
        have e : (n:ℝ) * Real.pi * x = Real.pi * t + a * Real.pi := by rw [ht]; ring
        rw [e, Real.sin_add_int_mul_pi, abs_mul]
        have e1 : |((-1:ℝ))^a| = 1 := by rw [abs_zpow]; simp
        rw [e1, one_mul]
        have hp := Real.pi_pos
        have h4 : |Real.pi * t| ≤ Real.pi / 2 := by
          rw [abs_mul, abs_of_pos hp]; nlinarith
        have h5 := Real.mul_abs_le_abs_sin h4
        rw [abs_mul, abs_of_pos hp] at h5
        have e3 : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by field_simp
        rwa [e3] at h5
      have h6 : 2 * c ≤ n * |Real.sin (n * Real.pi * x)| := by
        have := mul_le_mul_of_nonneg_left h3 hn'.le
        nlinarith
      have h7 : 2 * c * (n:ℝ)^2 ≤ (n:ℝ)^3 * |Real.sin (n * Real.pi * x)| := by
        have := mul_le_mul_of_nonneg_right h6 (sq_nonneg (n:ℝ))
        nlinarith
      have e : (1/(2*c)) * (1/(n:ℝ)^2) = 1 / (2*c*(n:ℝ)^2) := by field_simp
      rw [e, term, abs_div, abs_one, abs_mul, abs_of_pos (pow_pos hn' 3)]
      exact one_div_le_one_div_of_le (by positivity) h7
    refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) key ?_
    exact (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left _
  · intro hL hs
    have hirr := hL.irrational
    have h0 := hs.tendsto_atTop_zero
    have hp := Real.pi_pos
    rw [Metric.tendsto_atTop] at h0
    obtain ⟨N, hN⟩ := h0 (1/Real.pi) (by positivity)
    have hd : ∀ M : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ b : ℕ, 0 < b → b ≤ M → ∀ a : ℤ, δ ≤ |(b:ℝ) * x - a| := by
      intro M
      induction M with
      | zero => exact ⟨1, one_pos, fun b hb hb' => by omega⟩
      | succ M ih =>
        obtain ⟨δ, hδ, h⟩ := ih
        have hir : Irrational (((M+1 : ℕ) : ℝ) * x) := hirr.natCast_mul (Nat.succ_ne_zero M)
        have hpos : 0 < |((M+1 : ℕ) : ℝ) * x - round (((M+1 : ℕ) : ℝ) * x)| :=
          abs_pos.mpr (sub_ne_zero.mpr (hir.ne_int _))
        refine ⟨min δ _, lt_min hδ hpos, fun b hb hb' a => ?_⟩
        rcases Nat.lt_or_ge b (M+1) with h1 | h1
        · exact (min_le_left _ _).trans (h b hb (by omega) a)
        · have : b = M+1 := by omega
          subst this
          exact (min_le_right _ _).trans (round_le _ a)
    obtain ⟨δ, hδ, hδ'⟩ := hd N
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < δ / (N+1) by positivity) (show (1/2 : ℝ) < 1 by norm_num)
    obtain ⟨a, b, hb1, _, hab⟩ := hL (k+4)
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b by omega)
    push_cast at hab
    have hn2 : 2 ≤ n := by omega
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn2
    have hnpos : (0:ℝ) < n := by linarith
    have e : |(n:ℝ) * x - a| = n * |x - a / n| := by
      rw [← abs_of_pos hnpos, ← abs_mul, abs_of_pos hnpos]
      congr 1
      field_simp
    have hbig : N ≤ n := by
      by_contra hlt
      have h1 := hδ' n (by omega) (by omega) a
      rw [e] at h1
      have h2 : |x - a / n| < δ / (N+1) := by
        refine lt_of_lt_of_le hab (le_trans ?_ hk.le)
        rw [one_div_pow]
        apply one_div_le_one_div_of_le (by positivity)
        calc (2:ℝ)^k ≤ (n:ℝ)^k := pow_le_pow_left₀ (by norm_num) hn' k
          _ ≤ (n:ℝ)^(k+4) := pow_le_pow_right₀ (by linarith) (by omega)
      have h3 : (n:ℝ) ≤ N+1 := by
        have : n ≤ N + 1 := by omega
        exact_mod_cast this
      have h4 : (n:ℝ) * |x - a / n| < δ := by
        calc (n:ℝ) * |x - a / n| ≤ (N+1) * |x - a / n| := mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
          _ < (N+1) * (δ / (N+1)) := mul_lt_mul_of_pos_left h2 (by positivity)
          _ = δ := by field_simp
      linarith
    have h8 := hN n hbig
    rw [Real.dist_eq, sub_zero] at h8
    have hs0 : Real.sin (n * Real.pi * x) ≠ 0 := by
      intro h
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h
      have : (n:ℝ) * x = m := by
        apply mul_right_cancel₀ hp.ne'
        rw [hm]; ring
      exact (hirr.natCast_mul (show n ≠ 0 by omega)).ne_int m this
    have hsin : |Real.sin (n * Real.pi * x)| ≤ Real.pi * |(n:ℝ)*x - a| := by
      have e' : (n:ℝ) * Real.pi * x = Real.pi * ((n:ℝ)*x - a) + a * Real.pi := by ring
      rw [e', Real.sin_add_int_mul_pi, abs_mul]
      have e1 : |((-1:ℝ))^a| = 1 := by rw [abs_zpow]; simp
      rw [e1, one_mul]
      refine Real.abs_sin_le_abs.trans ?_
      rw [abs_mul, abs_of_pos hp]
    have h9 : (n:ℝ)^3 * |Real.sin (n * Real.pi * x)| ≤ Real.pi := by
      have h10 : |(n:ℝ)*x - a| * (n:ℝ)^3 ≤ 1 := by
        rw [e]
        have h11 := mul_le_mul_of_nonneg_left hab.le (show (0:ℝ) ≤ (n:ℝ)^4 by positivity)
        have h12 : (n:ℝ)^4 * (1 / (n:ℝ)^(k+4)) ≤ 1 := by
          rw [mul_one_div, div_le_one (by positivity)]
          exact pow_le_pow_right₀ (by linarith) (by omega)
        nlinarith
      calc (n:ℝ)^3 * |Real.sin (n * Real.pi * x)| ≤ (n:ℝ)^3 * (Real.pi * |(n:ℝ)*x - a|) :=
            mul_le_mul_of_nonneg_left hsin (by positivity)
        _ = Real.pi * (|(n:ℝ)*x - a| * (n:ℝ)^3) := by ring
        _ ≤ Real.pi * 1 := mul_le_mul_of_nonneg_left h10 hp.le
        _ = Real.pi := mul_one _
    have h13 : 1/Real.pi ≤ |term x n| := by
      rw [term, abs_div, abs_one, abs_mul, abs_of_pos (pow_pos hnpos 3)]
      exact one_div_le_one_div_of_le (mul_pos (pow_pos hnpos 3) (abs_pos.mpr hs0)) h9
    linarith
end OMAAux_S_mo_482338

theorem OMA.solution : type_of% @OMA.S_mo_482338.main := by exact @OMAAux_S_mo_482338.main_aux
