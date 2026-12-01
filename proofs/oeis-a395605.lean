import OMAStatements.S_oeis_a395605
import Mathlib

/-!
Take `p = 3 = prime(2)`.  Only `d = 1, 3` contribute to `B(3^k)`, so
`B(3^k) = x_k - x_{k-1}` with `x_k = Lucas(3^k)`.  From Binet, `L_{3m} = L_m^3 + 3 L_m` for odd
`m`, so `x_{k+1} = x_k^3 + 3 x_k`, and every `x_k ≡ 1 (mod 3)`.  Hence
`x_{k+1} - x_k = (x_k - x_{k-1}) (x_k^2 + x_k x_{k-1} + x_{k-1}^2 + 3)` and the second factor is
`3 t` with `t ≡ 2 (mod 3)`.  Thus `u_k = B(3^k)/3^k` is an integer with `u_k ≡ 1, 2, 1, 2, …
(mod 3)`.  Consecutive terms differ by a `3`-adic unit, so `u_k` does not converge in `ℚ_3`.
-/

namespace OMA.S_oeis_a395605.Proof

open OMA.S_oeis_a395605

noncomputable def φ : ℝ := (1 + Real.sqrt 5) / 2
noncomputable def ψ : ℝ := (1 - Real.sqrt 5) / 2

theorem h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem φ_sq : φ ^ 2 = φ + 1 := by unfold φ; linear_combination (1 / 4 : ℝ) * h5
theorem ψ_sq : ψ ^ 2 = ψ + 1 := by unfold ψ; linear_combination (1 / 4 : ℝ) * h5
theorem φψ : φ * ψ = -1 := by unfold φ ψ; linear_combination (-1 / 4 : ℝ) * h5

theorem binet : ∀ n : ℕ, (lucas n : ℝ) = φ ^ n + ψ ^ n
  | 0 => by norm_num [lucas]
  | 1 => by simp [lucas, φ, ψ]
  | n + 2 => by
    have h1 := binet (n + 1)
    have h2 := binet n
    simp only [lucas, Nat.cast_add]
    rw [h1, h2, pow_add φ n 2, pow_add ψ n 2, φ_sq, ψ_sq]
    ring

theorem lucas_triple (m : ℕ) (hm : Odd m) :
    (lucas (3 * m) : ℤ) = (lucas m : ℤ) ^ 3 + 3 * (lucas m : ℤ) := by
  have h : (lucas (3 * m) : ℝ) = (lucas m : ℝ) ^ 3 + 3 * (lucas m : ℝ) := by
    rw [binet, binet, pow_mul', pow_mul']
    have hodd : (φ * ψ) ^ m = -1 := by rw [φψ]; exact hm.neg_one_pow
    have e : (φ ^ m) ^ 3 + (ψ ^ m) ^ 3
        = (φ ^ m + ψ ^ m) ^ 3 - 3 * (φ * ψ) ^ m * (φ ^ m + ψ ^ m) := by ring
    rw [e, hodd]
    ring
  exact_mod_cast h

noncomputable def x (k : ℕ) : ℤ := lucas (3 ^ k)

theorem x_succ (k : ℕ) : x (k + 1) = x k ^ 3 + 3 * x k := by
  unfold x
  rw [pow_succ, mul_comm (3 ^ k) 3]
  exact lucas_triple _ (Odd.pow (by decide))

theorem x_zero : x 0 = 1 := by simp [x, lucas]

theorem x_mod (k : ℕ) : ∃ m : ℤ, x k = 3 * m + 1 := by
  induction k with
  | zero => exact ⟨0, by rw [x_zero]; ring⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨9 * m ^ 3 + 9 * m ^ 2 + 3 * m + 3 * m + 1, ?_⟩
    rw [x_succ, hm]
    ring

/-- The key congruence: `x_{k+1} - x_k = 3^(k+1) U` with `U ≡ 1` or `2 (mod 3)` by parity. -/
theorem step (k : ℕ) : ∃ U V : ℤ, x (k + 1) - x k = 3 ^ (k + 1) * U ∧
    U = 3 * V + (if k % 2 = 0 then 1 else 2) := by
  induction k with
  | zero =>
    refine ⟨1, 0, ?_, by simp⟩
    rw [x_succ, x_zero]; norm_num
  | succ k ih =>
    obtain ⟨U, V, hU, hV⟩ := ih
    obtain ⟨m, hm⟩ := x_mod k
    -- write `x_{k+1} = x_k + 3 d'` with `d' = 3^k U`
    set y := x k
    set d' := 3 ^ k * U
    have hxk1 : x (k + 1) = y + 3 * d' := by
      rw [show 3 * d' = 3 ^ (k + 1) * U by simp only [d']; ring]; linarith
    set t := y ^ 2 + 3 * y * d' + 3 * d' ^ 2 + 1
    have hfac : x (k + 1 + 1) - x (k + 1) = 3 ^ (k + 1 + 1) * (U * t) := by
      rw [x_succ (k + 1), hxk1]
      have : y + 3 * d' = x (k + 1) := hxk1.symm
      have hy : x (k + 1) = y ^ 3 + 3 * y := x_succ k
      have e2 : (y + 3 * d') = y ^ 3 + 3 * y := by rw [this, hy]
      calc (y + 3 * d') ^ 3 + 3 * (y + 3 * d') - (y + 3 * d')
          = (y + 3 * d') ^ 3 + 3 * (y + 3 * d') - (y ^ 3 + 3 * y) := by rw [← e2]
        _ = (3 * d') * (3 * t) := by simp only [t]; ring
        _ = 3 ^ (k + 1 + 1) * (U * t) := by simp only [d']; ring
    have ht : t = 3 * (3 * m ^ 2 + 2 * m + y * d' + d' ^ 2) + 2 := by
      simp only [t]; rw [hm]; ring
    set W := 3 * m ^ 2 + 2 * m + y * d' + d' ^ 2
    refine ⟨U * t, if k % 2 = 0 then V * (3 * W + 2) + W else V * (3 * W + 2) + 2 * W + 1,
      hfac, ?_⟩
    rw [ht, hV]
    by_cases hk : k % 2 = 0
    · have hk' : ¬ (k + 1) % 2 = 0 := by omega
      simp only [hk, hk', if_true, if_false]
      ring
    · have hk' : (k + 1) % 2 = 0 := by omega
      simp only [hk, hk', if_true, if_false]
      ring

theorem B_pow (k : ℕ) : B (3 ^ (k + 1)) = x (k + 1) - x k := by
  unfold B x
  rw [Nat.divisors_prime_pow Nat.prime_three, Finset.sum_map]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hzero : ∀ i ∈ Finset.range k,
      (ArithmeticFunction.moebius ((⟨fun j => 3 ^ j, Nat.pow_right_injective (by norm_num)⟩ :
        ℕ ↪ ℕ) (i + 1 + 1)) : ℤ) * (lucas (3 ^ (k + 1) / (⟨fun j => 3 ^ j,
          Nat.pow_right_injective (by norm_num)⟩ : ℕ ↪ ℕ) (i + 1 + 1)) : ℤ) = 0 := by
    intro i _
    simp only [Function.Embedding.coeFn_mk]
    rw [ArithmeticFunction.moebius_apply_prime_pow Nat.prime_three (by omega)]
    simp
  rw [Finset.sum_eq_zero hzero]
  simp only [Function.Embedding.coeFn_mk, zero_add, pow_zero, pow_one, Nat.div_one]
  rw [ArithmeticFunction.moebius_apply_prime Nat.prime_three]
  rw [show 3 ^ (k + 1) / 3 = 3 ^ k by rw [pow_succ]; simp]
  simp
  ring

end OMA.S_oeis_a395605.Proof

open OMA.S_oeis_a395605 OMA.S_oeis_a395605.Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a395605.main := by
  intro h
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨z, hz, -⟩ := h 2 3 (by norm_num) (by simp [Nat.nth_prime_one_eq_three]) (by norm_num)
    (by norm_num)
  -- the terms are integers
  have hterm : ∀ k : ℕ, ∃ U V : ℤ,
      (B (3 ^ (k + 1)) : ℚ_[3]) / ((3 : ℕ) : ℚ_[3]) ^ (k + 1) = (U : ℚ_[3]) ∧
      U = 3 * V + (if k % 2 = 0 then 1 else 2) := by
    intro k
    obtain ⟨U, V, hU, hV⟩ := step k
    refine ⟨U, V, ?_, hV⟩
    rw [B_pow, hU]
    push_cast
    field_simp
  rw [Metric.tendsto_atTop] at hz
  obtain ⟨N, hN⟩ := hz 1 one_pos
  obtain ⟨U, V, hU, hV⟩ := hterm N
  obtain ⟨U', V', hU', hV'⟩ := hterm (N + 1)
  have d1 := hN (N + 1) (by omega)
  have d2 := hN (N + 1 + 1) (by omega)
  rw [hU, dist_eq_norm] at d1
  rw [hU', dist_eq_norm] at d2
  have hmax : ‖((U - U' : ℤ) : ℚ_[3])‖ < 1 := by
    have e : ((U - U' : ℤ) : ℚ_[3]) = ((U : ℚ_[3]) - z) + -((U' : ℚ_[3]) - z) := by
      push_cast; ring
    rw [e]
    calc ‖((U : ℚ_[3]) - z) + -((U' : ℚ_[3]) - z)‖
        ≤ max ‖(U : ℚ_[3]) - z‖ ‖-((U' : ℚ_[3]) - z)‖ := Padic.nonarchimedean _ _
      _ < 1 := by rw [norm_neg]; exact max_lt d1 d2
  rw [Padic.norm_intCast_lt_one_iff] at hmax
  push_cast at hmax
  rw [hV, hV'] at hmax
  by_cases hk : N % 2 = 0
  · have hk' : ¬ (N + 1) % 2 = 0 := by omega
    simp only [hk, hk', if_true, if_false] at hmax
    omega
  · have hk' : (N + 1) % 2 = 0 := by omega
    simp only [hk, hk', if_true, if_false] at hmax
    omega
