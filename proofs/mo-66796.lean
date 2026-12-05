import OMAStatements.S_mo_66796

namespace OMA.P_mo_66796

/-- Mignotte's linear-forms lemma: triangle inequality after multiplying by `q / |β|`
and comparing `q * θ₂ + (u * p + q * v)` against the nearest-integer distance `|q * θ₂ - round (q * θ₂)|`. -/
theorem solution : ∀ (α β γ θ₁ θ₂ A Q : ℝ) (u v p : ℤ) (q : ℕ),
    α ≠ 0 → β ≠ 0 → γ ≠ 0 → |(u : ℝ)| ≤ A → 0 < Q →
    |θ₁ - α / β| < 1 / (100 * Q ^ 2) → |θ₂ - γ / β| < 1 / Q ^ 2 →
    1 ≤ q → (q : ℝ) ≤ Q → |θ₁ - (p : ℝ) / q| < 1 / (q : ℝ) ^ 2 →
    (q : ℝ) * |(q : ℝ) * θ₂ - round ((q : ℝ) * θ₂)| ≥ 1.01 * A + 2 →
    |(u : ℝ) * α + (v : ℝ) * β + γ| ≥ |β| / Q ^ 2 := by
  intro α β γ θ₁ θ₂ A Q u v p q _hα hβ _hγ huA hQ hθ₁ hθ₂ hq1 hqQ hpq hround
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ
  have hA_nonneg : 0 ≤ A := le_trans (abs_nonneg _) huA
  -- Nearest-integer property of `round`: `|x - round x| ≤ |x - k|` for every `k : ℤ`.
  have hnear : ∀ (x : ℝ) (k : ℤ), |x - round x| ≤ |x - (k : ℝ)| := by
    intro x k
    have hhalf := abs_sub_round x
    by_cases heq : k = round x
    · rw [heq]
    · have hdist : (1 : ℝ) ≤ |(k : ℝ) - (round x : ℝ)| := by
        have hne : k - round x ≠ 0 := sub_ne_zero.mpr heq
        have h1 : (1 : ℤ) ≤ |k - round x| := Int.one_le_abs hne
        have h2 : (1 : ℝ) ≤ (|k - round x| : ℝ) := by exact_mod_cast h1
        simpa [Int.cast_abs, Int.cast_sub] using h2
      have htri := abs_sub_le (k : ℝ) x (round x : ℝ)
      rw [abs_sub_comm (k : ℝ) x] at htri
      linarith
  let m : ℤ := u * p + (q : ℤ) * v
  have hm_le : |(q : ℝ) * θ₂ - round ((q : ℝ) * θ₂)| ≤ |(q : ℝ) * θ₂ + (m : ℝ)| := by
    have h1 := hnear ((q : ℝ) * θ₂) (-m)
    simpa [Int.cast_neg, sub_neg_eq_add] using h1
  -- Decompose `q * θ₂ + m` in terms of `Λ = u α + v β + γ` and the three approximation errors.
  have hdecomp : (q : ℝ) * θ₂ + (m : ℝ) =
      (q : ℝ) * (((u : ℝ) * α + (v : ℝ) * β + γ) / β) +
      (q : ℝ) * (θ₂ - γ / β) +
      (u : ℝ) * (q : ℝ) * (θ₁ - α / β) -
      (u : ℝ) * (q : ℝ) * (θ₁ - (p : ℝ) / q) := by
    dsimp only [m]
    push_cast
    field_simp [hβ, hq_pos.ne']
    ring
  have htri : |(q : ℝ) * θ₂ + (m : ℝ)| ≤
      (q : ℝ) * (|(u : ℝ) * α + (v : ℝ) * β + γ| / |β|) +
      (q : ℝ) * |θ₂ - γ / β| +
      |(u : ℝ)| * (q : ℝ) * |θ₁ - α / β| +
      |(u : ℝ)| * (q : ℝ) * |θ₁ - (p : ℝ) / q| := by
    rw [hdecomp]
    have h1 := abs_sub
      ((q : ℝ) * (((u : ℝ) * α + (v : ℝ) * β + γ) / β) +
        (q : ℝ) * (θ₂ - γ / β) + (u : ℝ) * (q : ℝ) * (θ₁ - α / β))
      ((u : ℝ) * (q : ℝ) * (θ₁ - (p : ℝ) / q))
    have h2 := abs_add_le
      ((q : ℝ) * (((u : ℝ) * α + (v : ℝ) * β + γ) / β) + (q : ℝ) * (θ₂ - γ / β))
      ((u : ℝ) * (q : ℝ) * (θ₁ - α / β))
    have h3 := abs_add_le
      ((q : ℝ) * (((u : ℝ) * α + (v : ℝ) * β + γ) / β))
      ((q : ℝ) * (θ₂ - γ / β))
    simp only [abs_mul, abs_div, abs_of_pos hq_pos] at h1 h2 h3
    linarith
  -- Multiply by `q` and bound each error term.
  have hq2_le : (q : ℝ) ^ 2 ≤ Q ^ 2 := by nlinarith
  have herr1 : (q : ℝ) ^ 2 * |θ₂ - γ / β| ≤ 1 := by
    have hlt : (q : ℝ) ^ 2 * |θ₂ - γ / β| ≤ (q : ℝ) ^ 2 * (1 / Q ^ 2) :=
      mul_le_mul_of_nonneg_left hθ₂.le (sq_nonneg _)
    have hle : (q : ℝ) ^ 2 * (1 / Q ^ 2) ≤ 1 := by
      rw [mul_one_div, div_le_one (sq_pos_of_pos hQ)]
      exact hq2_le
    linarith
  have herr2 : |(u : ℝ)| * (q : ℝ) ^ 2 * |θ₁ - α / β| ≤ 0.01 * A := by
    have h1 : |(u : ℝ)| * (q : ℝ) ^ 2 * |θ₁ - α / β| ≤ A * (q : ℝ) ^ 2 * (1 / (100 * Q ^ 2)) := by
      have hsq : 0 ≤ (q : ℝ) ^ 2 := sq_nonneg _
      have ha : |(u : ℝ)| * (q : ℝ) ^ 2 ≤ A * (q : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right huA hsq
      calc |(u : ℝ)| * (q : ℝ) ^ 2 * |θ₁ - α / β|
          ≤ A * (q : ℝ) ^ 2 * |θ₁ - α / β| := mul_le_mul_of_nonneg_right ha (abs_nonneg _)
        _ ≤ A * (q : ℝ) ^ 2 * (1 / (100 * Q ^ 2)) :=
            mul_le_mul_of_nonneg_left hθ₁.le (mul_nonneg hA_nonneg hsq)
    have h2 : (q : ℝ) ^ 2 * (1 / (100 * Q ^ 2)) ≤ (0.01 : ℝ) := by
      rw [mul_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < 100 * Q ^ 2)]
      linarith
    calc |(u : ℝ)| * (q : ℝ) ^ 2 * |θ₁ - α / β|
        ≤ A * ((q : ℝ) ^ 2 * (1 / (100 * Q ^ 2))) := by linarith
      _ ≤ A * 0.01 := mul_le_mul_of_nonneg_left h2 hA_nonneg
      _ = 0.01 * A := by ring
  have herr3 : |(u : ℝ)| * (q : ℝ) ^ 2 * |θ₁ - (p : ℝ) / q| ≤ A := by
    have h1 : (q : ℝ) ^ 2 * |θ₁ - (p : ℝ) / q| ≤ 1 := by
      have hlt : (q : ℝ) ^ 2 * |θ₁ - (p : ℝ) / q| ≤ (q : ℝ) ^ 2 * (1 / (q : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hpq.le (sq_nonneg _)
      have hcancel : (q : ℝ) ^ 2 * (1 / (q : ℝ) ^ 2) = 1 := by field_simp [hq_pos.ne']
      linarith
    calc |(u : ℝ)| * (q : ℝ) ^ 2 * |θ₁ - (p : ℝ) / q|
        = |(u : ℝ)| * ((q : ℝ) ^ 2 * |θ₁ - (p : ℝ) / q|) := by ring
      _ ≤ |(u : ℝ)| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ A := by linarith
  have hmul : (q : ℝ) * |(q : ℝ) * θ₂ - round ((q : ℝ) * θ₂)| ≤
      (q : ℝ) ^ 2 * (|(u : ℝ) * α + (v : ℝ) * β + γ| / |β|) +
      (q : ℝ) ^ 2 * |θ₂ - γ / β| +
      |(u : ℝ)| * (q : ℝ) ^ 2 * |θ₁ - α / β| +
      |(u : ℝ)| * (q : ℝ) ^ 2 * |θ₁ - (p : ℝ) / q| := by
    have h1 := mul_le_mul_of_nonneg_left (le_trans hm_le htri) hq_pos.le
    linarith
  have hmain_ge : 1 ≤ (q : ℝ) ^ 2 * (|(u : ℝ) * α + (v : ℝ) * β + γ| / |β|) := by linarith
  have hQ_ge : 1 ≤ Q ^ 2 * (|(u : ℝ) * α + (v : ℝ) * β + γ| / |β|) := by
    have hnn : 0 ≤ |(u : ℝ) * α + (v : ℝ) * β + γ| / |β| := div_nonneg (abs_nonneg _) hβ_pos.le
    have hle := mul_le_mul_of_nonneg_right hq2_le hnn
    linarith
  rw [ge_iff_le, div_le_iff₀ (sq_pos_of_pos hQ)]
  have hdiv : |β| ≤ Q ^ 2 * |(u : ℝ) * α + (v : ℝ) * β + γ| := by
    have hmulβ := mul_le_mul_of_nonneg_right hQ_ge hβ_pos.le
    rw [one_mul, mul_assoc, div_mul_cancel₀ _ hβ_pos.ne'] at hmulβ
    exact hmulβ
  linarith

end OMA.P_mo_66796

theorem OMA.solution : type_of% @OMA.S_mo_66796.main :=
  OMA.P_mo_66796.solution
