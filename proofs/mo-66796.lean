import OMAStatements.S_mo_66796

/-!
# Proof for MO 66796

Proves Mignotte's lower bound on `|u * α + v * β + γ|`: dividing by `|β|` and
multiplying by `q`, the integer `-(u * p + q * v)` approximates `q * θ₂` at distance
at least `|q * θ₂ - round (q * θ₂)|`, while the approximation errors contribute strictly
less than `0.01 * A + A + 1` after multiplying through by `q`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_66796.main := by
  intro α β γ θ₁ θ₂ A Q u v p q _ hβ _ hu hQ hθ₁ hθ₂ hq1 hqQ hθ₁pq hround
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast Nat.succ_le_iff.mp hq1
  have hq2_pos : (0 : ℝ) < (q : ℝ) ^ 2 := pow_pos hq_pos 2
  have hQ2_pos : (0 : ℝ) < Q ^ 2 := pow_pos hQ 2
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ
  have hA_nonneg : 0 ≤ A := (abs_nonneg _).trans hu
  let m : ℤ := -(u * p + (q : ℤ) * v)
  have hdist : |(q : ℝ) * θ₂ - round ((q : ℝ) * θ₂)| ≤
      |(q : ℝ) * θ₂ + (u : ℝ) * p + (q : ℝ) * v| := by
    have h := round_le ((q : ℝ) * θ₂) m
    have hm : (m : ℝ) = -((u : ℝ) * p + (q : ℝ) * v) := by push_cast [m]; ring
    rw [hm] at h
    rw [show (q : ℝ) * θ₂ + (u : ℝ) * p + (q : ℝ) * v =
      (q : ℝ) * θ₂ - -((u : ℝ) * p + (q : ℝ) * v) by ring]
    exact h
  have hdecomp :
      ((q : ℝ) * ((u : ℝ) * α + (v : ℝ) * β + γ)) / β =
        ((q : ℝ) * θ₂ + (u : ℝ) * p + (q : ℝ) * v) +
          ((u : ℝ) * (q : ℝ) * (α / β - θ₁) +
           (u : ℝ) * (q : ℝ) * (θ₁ - (p : ℝ) / q) +
           (q : ℝ) * (γ / β - θ₂)) := by
    field_simp
    ring
  have htri :
      |(q : ℝ) * θ₂ + (u : ℝ) * p + (q : ℝ) * v| ≤
        |((q : ℝ) * ((u : ℝ) * α + (v : ℝ) * β + γ)) / β| +
          |(u : ℝ) * (q : ℝ) * (α / β - θ₁)| +
          |(u : ℝ) * (q : ℝ) * (θ₁ - (p : ℝ) / q)| +
          |(q : ℝ) * (γ / β - θ₂)| := by
    have h1 := abs_add_le
      (((q : ℝ) * ((u : ℝ) * α + (v : ℝ) * β + γ)) / β)
      (-((u : ℝ) * (q : ℝ) * (α / β - θ₁) +
         (u : ℝ) * (q : ℝ) * (θ₁ - (p : ℝ) / q) +
         (q : ℝ) * (γ / β - θ₂)))
    have h2 :
        (q : ℝ) * θ₂ + (u : ℝ) * p + (q : ℝ) * v =
          ((q : ℝ) * ((u : ℝ) * α + (v : ℝ) * β + γ)) / β -
            ((u : ℝ) * (q : ℝ) * (α / β - θ₁) +
             (u : ℝ) * (q : ℝ) * (θ₁ - (p : ℝ) / q) +
             (q : ℝ) * (γ / β - θ₂)) := by
      rw [hdecomp]
      ring
    rw [← sub_eq_add_neg, ← h2, abs_neg] at h1
    have h3 := abs_add_le ((u : ℝ) * (q : ℝ) * (α / β - θ₁) +
      (u : ℝ) * (q : ℝ) * (θ₁ - (p : ℝ) / q)) ((q : ℝ) * (γ / β - θ₂))
    have h4 := abs_add_le ((u : ℝ) * (q : ℝ) * (α / β - θ₁))
      ((u : ℝ) * (q : ℝ) * (θ₁ - (p : ℝ) / q))
    linarith
  have hq2_le_Q2 : (q : ℝ) ^ 2 ≤ Q ^ 2 :=
    sq_le_sq' (by linarith [hq_pos]) hqQ
  have herr1 : (q : ℝ) * |(u : ℝ) * (q : ℝ) * (α / β - θ₁)| ≤ 0.01 * A := by
    rw [abs_mul, abs_mul, abs_of_pos hq_pos, abs_sub_comm]
    calc
      (q : ℝ) * (|(u : ℝ)| * (q : ℝ) * |θ₁ - α / β|)
          = |(u : ℝ)| * ((q : ℝ) ^ 2 * |θ₁ - α / β|) := by ring
      _ ≤ A * (Q ^ 2 * (1 / (100 * Q ^ 2))) :=
          mul_le_mul hu (mul_le_mul hq2_le_Q2 hθ₁.le (abs_nonneg _) hQ2_pos.le)
            (by positivity) hA_nonneg
      _ = 0.01 * A := by field_simp; ring
  have herr2 : (q : ℝ) * |(u : ℝ) * (q : ℝ) * (θ₁ - (p : ℝ) / q)| ≤ A := by
    rw [abs_mul, abs_mul, abs_of_pos hq_pos]
    calc
      (q : ℝ) * (|(u : ℝ)| * (q : ℝ) * |θ₁ - (p : ℝ) / q|)
          = |(u : ℝ)| * ((q : ℝ) ^ 2 * |θ₁ - (p : ℝ) / q|) := by ring
      _ ≤ A * ((q : ℝ) ^ 2 * (1 / (q : ℝ) ^ 2)) :=
          mul_le_mul hu (mul_le_mul_of_nonneg_left hθ₁pq.le hq2_pos.le)
            (by positivity) hA_nonneg
      _ = A := by field_simp
  have herr3 : (q : ℝ) * |(q : ℝ) * (γ / β - θ₂)| ≤ 1 := by
    rw [abs_mul, abs_of_pos hq_pos, abs_sub_comm]
    calc
      (q : ℝ) * ((q : ℝ) * |θ₂ - γ / β|) = (q : ℝ) ^ 2 * |θ₂ - γ / β| := by ring
      _ ≤ Q ^ 2 * (1 / Q ^ 2) := mul_le_mul hq2_le_Q2 hθ₂.le (abs_nonneg _) hQ2_pos.le
      _ = 1 := by field_simp
  have hmul : 1 ≤ (q : ℝ) * |((q : ℝ) * ((u : ℝ) * α + (v : ℝ) * β + γ)) / β| := by
    have hq_htri := mul_le_mul_of_nonneg_left (hdist.trans htri) hq_pos.le
    linarith
  have hfinal : |β| / Q ^ 2 ≤ |β| / (q : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left hβ_pos.le hq2_pos hq2_le_Q2
  have hq2_bound : |β| / (q : ℝ) ^ 2 ≤ |(u : ℝ) * α + (v : ℝ) * β + γ| := by
    rw [div_le_iff₀ hq2_pos]
    have hrew :
        (q : ℝ) * |((q : ℝ) * ((u : ℝ) * α + (v : ℝ) * β + γ)) / β| =
          ((q : ℝ) ^ 2 * |(u : ℝ) * α + (v : ℝ) * β + γ|) / |β| := by
      rw [abs_div, abs_mul, abs_of_pos hq_pos]
      ring
    rw [hrew, le_div_iff₀ hβ_pos, one_mul] at hmul
    linarith
  exact hfinal.trans hq2_bound
