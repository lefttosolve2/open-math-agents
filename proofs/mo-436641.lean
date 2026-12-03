import OMAStatements.S_mo_436641

namespace OMA.X_mo_436641

noncomputable def a (σ : ℝ) (k : ℕ) : ℝ := ((Nat.nth Nat.Prime k : ℕ) : ℝ) ^ (-σ)

lemma prime_ge (k : ℕ) : 2 ≤ Nat.nth Nat.Prime k := (Nat.prime_nth_prime k).two_le

lemma a_nonneg (σ : ℝ) (k : ℕ) : 0 ≤ a σ k := by
  unfold a; positivity

lemma a_le_half (σ : ℝ) (hσ : 1 < σ) (k : ℕ) : a σ k ≤ 1 / 2 := by
  unfold a
  have h2 : (2 : ℝ) ≤ ((Nat.nth Nat.Prime k : ℕ) : ℝ) := by exact_mod_cast prime_ge k
  have h1 : (1 : ℝ) ≤ ((Nat.nth Nat.Prime k : ℕ) : ℝ) := by linarith
  calc ((Nat.nth Nat.Prime k : ℕ) : ℝ) ^ (-σ) ≤ ((Nat.nth Nat.Prime k : ℕ) : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    _ = 1 / ((Nat.nth Nat.Prime k : ℕ) : ℝ) := by rw [Real.rpow_neg_one]; ring
    _ ≤ 1 / 2 := by
        apply one_div_le_one_div_of_le (by norm_num) h2

lemma a_summable (σ : ℝ) (hσ : 1 < σ) : Summable (a σ) := by
  have h : Summable (fun m : ℕ => (m : ℝ) ^ (-σ)) := Real.summable_nat_rpow.2 (by linarith)
  exact h.comp_injective (Nat.nth_injective Nat.infinite_setOf_prime)

lemma norm_cpow (σ t : ℝ) (k : ℕ) :
    ‖((Nat.nth Nat.Prime k : ℕ) : ℂ) ^ (-((σ : ℂ) + t * Complex.I))‖ = a σ k := by
  unfold a
  have hp : 0 < Nat.nth Nat.Prime k := by have := prime_ge k; omega
  rw [Complex.norm_natCast_cpow_of_pos hp]
  congr 1
  simp

lemma log_bound (x f : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (h1 : 1 - x ≤ f) (h2 : f ≤ 1 + x) :
    |Real.log f| ≤ 2 * x := by
  have hf : 0 < f := by linarith
  rw [abs_le]
  constructor
  · have := Real.one_sub_inv_le_log_of_pos hf
    have hinv : f⁻¹ ≤ 1 + 2 * x := by
      rw [inv_le_comm₀ hf (by linarith)]
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  · have := Real.log_le_sub_one_of_pos hf
    linarith

end OMA.X_mo_436641

open OMA.X_mo_436641 in
theorem OMA.solution : type_of% @OMA.S_mo_436641.main := by
  intro σ hσ ε hε
  have ha := a_summable σ hσ
  have htail : Filter.Tendsto (fun n => ∑' k, a σ (k + n)) Filter.atTop (nhds 0) :=
    tendsto_sum_nat_add (a σ)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    ((tendsto_order.1 htail).2 (min (ε / 4) (1 / 2)) (by positivity))
  refine ⟨N, fun n hn t => ?_⟩
  have hTn := hN n hn
  set f : ℕ → ℝ := fun k => ‖1 - ((Nat.nth Nat.Prime (k + n) : ℕ) : ℂ) ^
      (-((σ : ℂ) + t * Complex.I))‖ with hfdef
  have hlow : ∀ k, 1 - a σ (k + n) ≤ f k := by
    intro k
    have := norm_sub_norm_le (1 : ℂ) (((Nat.nth Nat.Prime (k + n) : ℕ) : ℂ) ^
      (-((σ : ℂ) + t * Complex.I)))
    rw [norm_one, norm_cpow] at this
    exact this
  have hup : ∀ k, f k ≤ 1 + a σ (k + n) := by
    intro k
    have := norm_sub_le (1 : ℂ) (((Nat.nth Nat.Prime (k + n) : ℕ) : ℂ) ^
      (-((σ : ℂ) + t * Complex.I)))
    rw [norm_one, norm_cpow] at this
    exact this
  have hpos : ∀ k, 0 < f k := fun k => by
    have := hlow k; have := a_le_half σ hσ (k + n); linarith
  have hlog : ∀ k, |Real.log (f k)| ≤ 2 * a σ (k + n) := fun k =>
    log_bound _ _ (a_nonneg σ _) (a_le_half σ hσ _) (hlow k) (hup k)
  have hsa : Summable (fun k => 2 * a σ (k + n)) :=
    ((summable_nat_add_iff n).2 ha).mul_left 2
  have hsl : Summable (fun k => Real.log (f k)) :=
    Summable.of_norm_bounded hsa (fun k => by rw [Real.norm_eq_abs]; exact hlog k)
  have heq := Real.rexp_tsum_eq_tprod hpos hsl
  show |(∏' k, f k) - 1| < ε
  rw [← heq]
  have hS : |∑' k, Real.log (f k)| ≤ 2 * ∑' k, a σ (k + n) := by
    calc |∑' k, Real.log (f k)| ≤ ∑' k, |Real.log (f k)| := by
          have := norm_tsum_le_tsum_norm hsl.norm
          simpa [Real.norm_eq_abs] using this
      _ ≤ ∑' k, 2 * a σ (k + n) :=
          Summable.tsum_le_tsum hlog hsl.abs hsa
      _ = 2 * ∑' k, a σ (k + n) := tsum_mul_left
  have hm1 : ∑' k, a σ (k + n) < ε / 4 := lt_of_lt_of_le hTn (min_le_left _ _)
  have hm2 : ∑' k, a σ (k + n) < 1 / 2 := lt_of_lt_of_le hTn (min_le_right _ _)
  have hle1 : |∑' k, Real.log (f k)| ≤ 1 := by linarith
  have := Real.abs_exp_sub_one_le hle1
  linarith
