import OMAStatements.S_mo_436632

namespace OMA.R_mo_436632_R1

open OMA.S_mo_436632

private theorem factorial_lower (n k : ℕ) :
    (n.factorial : ℝ) * ((n : ℝ) + 1) ^ k ≤ ((n + k).factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    change (n.factorial : ℝ) * ((n : ℝ) + 1) ^ (k + 1) ≤ ((n + k + 1).factorial : ℝ)
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
    calc
      (n.factorial : ℝ) * (((n : ℝ) + 1) ^ k * ((n : ℝ) + 1)) ≤
          ((n + k).factorial : ℝ) * ((n : ℝ) + 1) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ih (by positivity)
      _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
          (by positivity)

/-- A geometric majorant keeps the entire tail smaller than the positive first term. -/
private theorem bessel_pos_near_zero (n : ℕ) {x : ℝ} (hx : 0 < x)
    (hsmall : x ^ 2 ≤ (n : ℝ) + 1) : 0 < besselJ n x := by
  let A : ℝ := (x / 2) ^ n / (n.factorial : ℝ)
  let v (k : ℕ) : ℝ := (-1 : ℝ) ^ k * (x / 2) ^ (n + 2 * k) /
    ((k.factorial : ℝ) * ((n + k).factorial : ℝ))
  have hA : 0 < A := by dsimp [A]; positivity
  have hquarter : (x / 2) ^ 2 ≤ ((n : ℝ) + 1) * (1 / 4) := by nlinarith
  have hv (k : ℕ) : ‖v k‖ ≤ A * (1 / 4 : ℝ) ^ k := by
    have hden : 0 < (k.factorial : ℝ) * ((n + k).factorial : ℝ) := by positivity
    have hfac : (n.factorial : ℝ) * ((n : ℝ) + 1) ^ k ≤
        (k.factorial : ℝ) * ((n + k).factorial : ℝ) := by
      calc
        _ ≤ ((n + k).factorial : ℝ) := factorial_lower n k
        _ ≤ _ := le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.factorial_pos k)
    have hbase : 0 ≤ x / 2 := by positivity
    simp only [v, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_of_nonneg hbase, abs_of_pos hden, pow_add, pow_mul]
    apply (div_le_iff₀ hden).2
    calc
      _ ≤ (x / 2) ^ n * (((n : ℝ) + 1) * (1 / 4)) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hquarter k) (by positivity)
      _ = (A * (1 / 4 : ℝ) ^ k) * ((n.factorial : ℝ) * ((n : ℝ) + 1) ^ k) := by
        rw [mul_pow]
        dsimp [A]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hfac (by positivity)
  have hg : HasSum (fun k : ℕ => (1 / 4 : ℝ) ^ k) (1 - 1 / 4)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hs : Summable v := Summable.of_norm_bounded (hg.mul_left A).summable hv
  have hmajor : HasSum (fun k : ℕ => A * (1 / 4 : ℝ) ^ (k + 1)) (A / 3) := by
    have heq : (fun k : ℕ => A * (1 / 4 : ℝ) ^ (k + 1)) =
        fun k => (A * (1 / 4)) * (1 / 4) ^ k := by
      funext k
      rw [pow_succ]
      ring
    rw [heq, show A / 3 = A * (1 / 4) * (1 - 1 / 4)⁻¹ by ring]
    exact hg.mul_left _
  have ht : Summable (fun k : ℕ => ‖v (k + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hv (k + 1)) hmajor.summable
  have htail : ‖∑' k : ℕ, v (k + 1)‖ ≤ A / 3 := by
    rw [← hmajor.tsum_eq]
    exact (norm_tsum_le_tsum_norm ht).trans
      (ht.tsum_le_tsum (fun k => hv (k + 1)) hmajor.summable)
  have hv0 : v 0 = A := by simp [v, A]
  change 0 < ∑' k, v k
  rw [hs.tsum_eq_zero_add, hv0]
  rw [Real.norm_eq_abs] at htail
  linarith [neg_abs_le (∑' k : ℕ, v (k + 1))]

private theorem zero_above_order (n : ℕ) {x : ℝ} (hx : 0 < x) (h : besselJ n x = 0) :
    (n : ℝ) + 1 < x ^ 2 := by
  by_contra! hn
  exact (ne_of_gt (bessel_pos_near_zero n hx hn)) h

private theorem one_le_of_zero (n : ℕ) {x : ℝ} (hx : 0 < x) (h : besselJ n x = 0) :
    1 ≤ x := by
  by_contra! hxone
  have hsq := pow_le_pow_left₀ hx.le hxone.le 2
  linarith [zero_above_order n hx h, Nat.cast_nonneg (α := ℝ) n]

/-- Comparable zeros for orders of the same parity. -/
def H1 : Prop := ∃ c α : ℝ, 0 < c ∧ 0 < α ∧
  ∀ (μ ν : ℕ), μ ≠ ν → μ % 2 = ν % 2 → ∀ x y : ℝ,
    0 < x → (μ : ℝ) + 1 < x ^ 2 → (ν : ℝ) + 1 < y ^ 2 → x ≤ y → y ≤ 2 * x →
    besselJ μ x = 0 → besselJ ν y = 0 → c * x ^ (-α) ≤ y - x

/-- Comparable zeros for orders of opposite parity. -/
def H2 : Prop := ∃ c α : ℝ, 0 < c ∧ 0 < α ∧
  ∀ (μ ν : ℕ), μ ≠ ν → μ % 2 ≠ ν % 2 → ∀ x y : ℝ,
    0 < x → (μ : ℝ) + 1 < x ^ 2 → (ν : ℝ) + 1 < y ^ 2 → x ≤ y → y ≤ 2 * x →
    besselJ μ x = 0 → besselJ ν y = 0 → c * x ^ (-α) ≤ y - x

theorem main : H1 → H2 → type_of% @OMA.S_mo_436632.main := by
  rintro ⟨c₁, a₁, hc₁, ha₁, same⟩ ⟨c₂, a₂, hc₂, ha₂, opposite⟩
  let c : ℝ := min (1 / 2) (min c₁ c₂)
  let α : ℝ := max a₁ a₂
  have hc : 0 < c := lt_min (by norm_num) (lt_min hc₁ hc₂)
  have hα : 0 < α := ha₁.trans_le (le_max_left _ _)
  have ordered (μ ν : ℕ) (hne : μ ≠ ν) (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
      (hxy : x ≤ y) (hμ : besselJ μ x = 0) (hν : besselJ ν y = 0) :
      c * x ^ (-α) ≤ y - x := by
    have hx1 : 1 ≤ x := one_le_of_zero μ hx hμ
    by_cases hnear : y ≤ 2 * x
    · have hμsmall := zero_above_order μ hx hμ
      have hνsmall := zero_above_order ν hy hν
      have transfer (d a : ℝ) (hd : c ≤ d) (ha : a ≤ α) :
          c * x ^ (-α) ≤ d * x ^ (-a) :=
        mul_le_mul hd (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg ha))
          (Real.rpow_nonneg hx.le _) (hc.le.trans hd)
      by_cases hp : μ % 2 = ν % 2
      · exact (transfer c₁ a₁ ((min_le_right _ _).trans (min_le_left _ _))
          (le_max_left _ _)).trans (same μ ν hne hp x y hx hμsmall hνsmall hxy hnear hμ hν)
      · exact (transfer c₂ a₂ ((min_le_right _ _).trans (min_le_right _ _))
          (le_max_right _ _)).trans (opposite μ ν hne hp x y hx hμsmall hνsmall hxy hnear hμ hν)
    · have hpow : x ^ (-α) ≤ 1 := by
        simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hx1 (neg_nonpos.mpr hα.le)
      calc
        c * x ^ (-α) ≤ c * 1 := mul_le_mul_of_nonneg_left hpow hc.le
        _ ≤ 1 / 2 := by simpa only [mul_one] using min_le_left (1 / 2 : ℝ) (min c₁ c₂)
        _ ≤ y - x := by linarith
  refine ⟨c, α, hc, hα, ?_⟩
  intro μ ν hne x y hx hy hμ hν
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
    exact ordered μ ν hne x y hx hy hxy hμ hν
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hy hyx (neg_nonpos.mpr hα.le)) hc.le).trans
      (ordered ν μ (Ne.symm hne) y x hy hx hyx hν hμ)

end OMA.R_mo_436632_R1
