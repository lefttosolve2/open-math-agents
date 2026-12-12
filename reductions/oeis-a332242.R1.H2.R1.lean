import OMAReductions.R_oeis_a332242_R1

/- A Fourier criterion on the first 3k decimal scales of k!.
Credit: @billylubanski. -/

namespace OMA.R_oeis_a332242_R1_H2_R1

open OMA.S_oeis_a332242 Finset Real

/-- Real part of the sum along the normalized factorial residues. -/
def H1 : Prop := ∀ k : ℕ, 10000 < k →
    ∑ j ∈ range (3*k), cos (2 * π * (k.factorial % 10^(j+1) : ℕ) / 10^(j+1)) ≤ 4 * (k:ℝ) / 5

/-- Imaginary part, with a separate one-sided bound. -/
def H2 : Prop := ∀ k : ℕ, 10000 < k →
    ∑ j ∈ range (3*k), sin (2 * π * (k.factorial % 10^(j+1) : ℕ) / 10^(j+1)) ≤ 2 * (k:ℝ) / 5

/-- The prefix may include arbitrarily many padded leading zeroes. -/
theorem prefix_count (N n : ℕ) :
    (∑ j ∈ range N, if n / 10^j % 10 = 0 then 0 else 1) ≤ nonzeroDigits n := by
  induction N generalizing n with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ']
    have tail : ∀ j : ℕ, n / 10^(j+1) = n / 10 / 10^j := by
      intro j
      rw [Nat.div_div_eq_div_mul,pow_succ',Nat.mul_comm 10]
    simp only [tail,pow_zero,Nat.div_one]
    have h := ih (n / 10)
    by_cases hn : n = 0
    · simp [hn]
    · unfold nonzeroDigits at *
      rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn]
      by_cases hd : n % 10 = 0
      · simpa [hd] using h
      · simpa [hd] using Nat.add_le_add_right h 1

/-- The linear functional 3 cos + sin is at least 3 on the zero-digit arc. -/
theorem arc {θ : ℝ} (hθ : 0 ≤ θ) (hπ : θ ≤ π/5) :
    3 ≤ 3*cos θ + sin θ := by
  have hp : π/5 ≤ π := by linarith [Real.pi_pos]
  have hs := sin_nonneg_of_nonneg_of_le_pi hθ (hπ.trans hp)
  have hc := cos_le_cos_of_nonneg_of_le_pi hθ hp hπ
  rw [cos_pi_div_five] at hc
  have he : (4:ℝ)/5 ≤ cos θ := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_nonneg (5:ℝ)]
  have hu := cos_le_one θ
  by_contra! h
  nlinarith [sin_sq_add_cos_sq θ,
    mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr he),
    mul_pos (show 0 < 3 - 3*cos θ - sin θ by linarith)
      (show 0 < 3 - 3*cos θ + sin θ by linarith)]

theorem circle (θ : ℝ) : -19 ≤ 6*(3*cos θ + sin θ) := by
  by_contra! h
  have hsq := sq_nonneg (cos θ - 3*sin θ)
  nlinarith [sin_sq_add_cos_sq θ,sq_nonneg (6*(3*cos θ + sin θ)+19)]

theorem scale (n j : ℕ) :
    let θ := 2 * π * (n % 10^(j+1) : ℕ) / 10^(j+1)
    18 ≤ 6*(3*cos θ + sin θ) + 37 * (if n / 10^j % 10 = 0 then (0:ℝ) else 1) := by
  intro θ
  split
  next h =>
    have lt : n % 10^(j+1) < 10^j := by
      rw [← Nat.div_eq_zero_iff_lt (by positivity),pow_succ,Nat.mod_mul_right_div_self,h]
    have hl : (↑(n % 10^(j+1)) : ℝ) < 10^j := by exact_mod_cast lt
    have hu : θ ≤ π/5 := by
      unfold θ
      apply (div_le_iff₀ (by positivity)).mpr
      rw [pow_succ (10:ℝ) j]
      nlinarith [mul_lt_mul_of_pos_left hl Real.pi_pos]
    have h0 : 0 ≤ θ := by unfold θ; positivity
    linarith [arc h0 hu]
  next => linarith [circle θ]

/-- An unconditional lower bound on the actual nonzero count from two
trigonometric sums. The statement applies to every natural number. -/
theorem estimate (n N : ℕ) :
    let θ := fun j : ℕ => 2 * π * (n % 10^(j+1) : ℕ) / 10^(j+1)
    18 * (N:ℝ) ≤ 6 * (3 * ∑ j ∈ range N, cos (θ j) + ∑ j ∈ range N, sin (θ j)) +
      37 * nonzeroDigits n := by
  intro θ
  have h := sum_le_sum (s := range N) (fun j _ => scale n j)
  simp only [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, ← mul_sum] at h
  have hc : (∑ j ∈ range N, if n / 10^j % 10 = 0 then (0:ℝ) else 1) ≤ nonzeroDigits n := by
    exact_mod_cast prefix_count N n
  rw [mul_comm (18:ℝ)]
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (by norm_num)))

theorem strict : H1 → H2 → ∀ k : ℕ, 10000 < k → k < nonzeroDigits k.factorial := by
  intro hc hs k hk
  by_contra! heq
  have h := estimate k.factorial (3*k)
  dsimp only at h
  have hcount : (nonzeroDigits k.factorial : ℝ) ≤ k := by exact_mod_cast heq
  push_cast at h
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  linarith [hc k hk,hs k hk]

theorem main : H1 → H2 → OMA.R_oeis_a332242_R1.H2 := by
  intro hc hs k hk
  exact (strict hc hs k hk).ne' 

end OMA.R_oeis_a332242_R1_H2_R1


