import OMAStatements.S_mo_508309
import Mathlib

namespace OMA.MO508309

open Polynomial OMA.S_mo_508309

/-- The counterexample polynomial `x^2 + x - 6 = (x - 2)(x + 3)`. -/
noncomputable def P0 : ℤ[X] := X ^ 2 + (X - C 6)

/-- `E j = (3^j - (-2)^j)/5`, so that `a_k = E (k-1)`. -/
def E (j : ℕ) : ℤ := (3 ^ j - (-2) ^ j) / 5

lemma E5 (j : ℕ) : 5 * E j = 3 ^ j - (-2) ^ j := by
  have h : (3 - (-2) : ℤ) ∣ 3 ^ j - (-2) ^ j := sub_dvd_pow_sub_pow 3 (-2) j
  have h5 : (3 - (-2) : ℤ) = 5 := by norm_num
  rw [h5] at h
  exact Int.mul_ediv_cancel' h

lemma Eq (j : ℕ) : ((E j : ℤ) : ℚ) = (3 ^ j - (-2) ^ j) / 5 := by
  have := congrArg (Int.cast : ℤ → ℚ) (E5 j)
  push_cast at this
  linarith

lemma P0_deg : degree (X - C 6 : ℤ[X]) < ((2 : ℕ) : WithBot ℕ) := by
  rw [degree_X_sub_C]; norm_num

lemma P0_monic : P0.Monic := monic_X_pow_add P0_deg

lemma P0_natDegree : P0.natDegree = 2 := by
  unfold P0
  compute_degree!

lemma denom0 : denomPoly P0 1 = 1 - X - C 6 * X ^ 2 := by
  unfold denomPoly
  rw [P0_natDegree]
  have c0 : P0.coeff 0 = -6 := by simp [P0]
  have c1 : P0.coeff 1 = 1 := by simp [P0, coeff_X]
  have c2 : P0.coeff 2 = 1 := by simp [P0, coeff_X]
  have h6 : (C 6 : ℚ[X]) = 6 := map_ofNat C 6
  simp [Finset.sum_range_succ, c0, c1, c2]
  rw [h6]
  ring

/-- The power series `∑ E(k-1) x^k`. -/
noncomputable def S : PowerSeries ℚ := PowerSeries.mk fun k => ((E (k - 1) : ℤ) : ℚ)

lemma QS : ((denomPoly P0 1 : ℚ[X]) : PowerSeries ℚ) * S = PowerSeries.X ^ 2 := by
  rw [denom0]
  have hc : ((1 - X - C 6 * X ^ 2 : ℚ[X]) : PowerSeries ℚ)
      = 1 - PowerSeries.X - PowerSeries.C 6 * PowerSeries.X ^ 2 := by
    simp
  rw [hc]
  ext k
  rw [sub_mul, sub_mul, one_mul, map_sub, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
  rcases k with _ | _ | _ | k
  · simp [S, E, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow_mul']
  · simp [S, E, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_succ_X_mul]
  · simp [S, E, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_succ_X_mul]
  · simp only [PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_succ_X_mul,
      S, PowerSeries.coeff_mk]
    simp only [show k + 1 + 1 + 1 - 1 = k + 2 from rfl, show k + 1 + 1 - 1 = k + 1 from rfl,
      show 2 ≤ k + 1 + 1 + 1 from by omega, if_true, show k + 1 + 1 + 1 - 2 - 1 = k from by omega,
      show ¬ (k + 1 + 1 + 1 = 2) from by omega, if_false, Eq]
    ring

lemma a0 (k : ℕ) : a P0 1 k = ((E (k - 1) : ℤ) : ℚ) := by
  unfold a
  rw [P0_natDegree, ← QS]
  have hcc : PowerSeries.constantCoeff ((denomPoly P0 1 : ℚ[X]) : PowerSeries ℚ) ≠ 0 := by
    rw [denom0]; simp
  rw [mul_comm _ S, mul_assoc, PowerSeries.mul_inv_cancel _ hcc, mul_one, S, PowerSeries.coeff_mk]


/-! ### Integer arithmetic -/

/-- Partial quotients `A_k = ∑_{i ≤ k} a_i b^(k-i)`. -/
def Aseq (b : ℤ) : ℕ → ℤ
  | 0 => 0
  | (k + 1) => b * Aseq b k + E k

lemma Aid (b : ℤ) (k : ℕ) :
    5 * b ^ k = 5 * ((b - 3) * (b + 2)) * Aseq b k + (3 ^ k * (b + 2) - (-2) ^ k * (b - 3)) := by
  induction k with
  | zero => simp [Aseq]
  | succ k ih =>
    have hE := E5 k
    simp only [Aseq, pow_succ]
    linear_combination b * ih - ((b - 3) * (b + 2)) * hE

lemma floor_div (B Pv q : ℤ) (hP : 0 < Pv) (h1 : Pv * q ≤ B) (h2 : B < Pv * (q + 1)) :
    ⌊(B : ℚ) / (Pv : ℚ)⌋ = q := by
  have hP' : (0 : ℚ) < Pv := by exact_mod_cast hP
  rw [Int.floor_eq_iff, le_div_iff₀ hP', div_lt_iff₀ hP']
  constructor
  · have : ((Pv * q : ℤ) : ℚ) ≤ B := by exact_mod_cast h1
    push_cast at this
    linarith
  · have : ((B : ℤ) : ℚ) < ((Pv * (q + 1) : ℤ) : ℚ) := by exact_mod_cast h2
    push_cast at this
    linarith

lemma floor_of (b A R5 Pv : ℤ) (k : ℕ) (hP : 0 < Pv) (hid : 5 * b ^ k = 5 * Pv * A + R5)
    (c : ℤ) (h1 : 5 * Pv * c ≤ R5) (h2 : R5 < 5 * Pv * (c + 1)) :
    ⌊((b ^ k : ℤ) : ℚ) / ((Pv : ℤ) : ℚ)⌋ = A + c :=
  floor_div _ _ _ hP (by nlinarith) (by nlinarith)

lemma pow_facts (j : ℕ) : (0 : ℤ) < 2 ^ j ∧ (2 : ℤ) ^ j ≤ 3 ^ j :=
  ⟨by positivity, pow_le_pow_left₀ (by norm_num) (by norm_num) j⟩

lemma L1 (k : ℕ) (hk : 4 ≤ k) : (6 : ℤ) * 2 ^ k < 3 ^ k + 30 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h3 : (81 : ℤ) ≤ 3 ^ k := by
      calc (81 : ℤ) = 3 ^ 4 := by norm_num
        _ ≤ 3 ^ k := pow_le_pow_right₀ (by norm_num) hk
    rw [pow_succ, pow_succ]
    linarith

lemma L2 (k : ℕ) (hk : 3 ≤ k) : (4 : ℤ) * 2 ^ k ≤ 3 ^ k + 20 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h3 : (27 : ℤ) ≤ 3 ^ k := by
      calc (27 : ℤ) = 3 ^ 3 := by norm_num
        _ ≤ 3 ^ k := pow_le_pow_right₀ (by norm_num) hk
    rw [pow_succ, pow_succ]
    linarith

/-- The value of the digit `d_(j+1)(n)` (with `b = n + 1`) in the four relevant situations. -/
lemma core (j : ℕ) (hj : 2 ≤ j) (n : ℕ) :
    ((Odd (j + 1) ∧ E (j + 1) + 2 ≤ (n : ℤ)) ∨ (Even (j + 1) ∧ E (j + 1) + 3 ≤ (n : ℤ)) →
      ⌊((((n : ℤ) + 1) ^ (j + 1) : ℤ) : ℚ) /
        (((((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) + 2) : ℤ) : ℚ)⌋ % ((n : ℤ) + 1) = E j) ∧
    ((Odd (j + 1) ∧ (n : ℤ) = E (j + 1) + 1) ∨ (Even (j + 1) ∧ (n : ℤ) = E (j + 1) + 2) →
      ⌊((((n : ℤ) + 1) ^ (j + 1) : ℤ) : ℚ) /
        (((((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) + 2) : ℤ) : ℚ)⌋ % ((n : ℤ) + 1) ≠ E j) := by
  have hAid := Aid ((n : ℤ) + 1) (j + 1)
  have h5e := E5 (j + 1)
  have h5e' := E5 j
  obtain ⟨hq0, hqt⟩ := pow_facts j
  have ht9 : (9 : ℤ) ≤ 3 ^ j := by
    calc (9 : ℤ) = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ j := pow_le_pow_right₀ (by norm_num) hj
  have hq4 : (4 : ℤ) ≤ 2 ^ j := by
    calc (4 : ℤ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
  have h3q : 3 * (2 : ℤ) ^ j ≤ 2 * 3 ^ j := by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have := (pow_facts j').2
    rw [pow_succ, pow_succ]
    linarith
  have hL2 := L2 (j + 1) (by omega)
  have hT : (3 : ℤ) ^ (j + 1) = 3 * 3 ^ j := by rw [pow_succ]; ring
  have hP2 : (2 : ℤ) ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  have hWw : (-2 : ℤ) ^ (j + 1) = -2 * (-2) ^ j := by rw [pow_succ]; ring
  rw [hT, hP2] at hL2
  rw [hT, hWw] at hAid h5e
  have hA : Aseq ((n : ℤ) + 1) (j + 1) = E j + ((n : ℤ) + 1) * Aseq ((n : ℤ) + 1) j := by
    simp only [Aseq]; ring
  have hAmod : 0 ≤ E j → E j < (n : ℤ) + 1 → Aseq ((n : ℤ) + 1) (j + 1) % ((n : ℤ) + 1) = E j := by
    intro h0 h1
    rw [hA, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h1]
  have hodd : Odd (j + 1) → (-2 : ℤ) ^ j = 2 ^ j := by
    intro h
    have hj' : Even j := by
      rcases Nat.even_or_odd j with h' | h'
      · exact h'
      · exact absurd h'.add_one (Nat.not_even_iff_odd.mpr h)
    rw [hj'.neg_pow]
  have heven : Even (j + 1) → (-2 : ℤ) ^ j = -2 ^ j := by
    intro h
    have hj' : Odd j := by
      rcases Nat.even_or_odd j with h' | h'
      · exact absurd h'.add_one (Nat.not_odd_iff_even.mpr h)
      · exact h'
    rw [hj'.neg_pow]
  have hL1 : Even (j + 1) → 12 * (2 : ℤ) ^ j < 3 * 3 ^ j + 30 := by
    intro h
    have h4 : 4 ≤ j + 1 := by
      obtain ⟨r, hr⟩ := h
      omega
    have := L1 (j + 1) h4
    rw [hT, hP2] at this
    linarith
  generalize hb : (n : ℤ) + 1 = b at *
  generalize he : E (j + 1) = e at *
  generalize he' : E j = e' at *
  generalize hAA : Aseq b (j + 1) = A at *
  generalize hq : (2 : ℤ) ^ j = q at *
  generalize ht : (3 : ℤ) ^ j = t at *
  have hn : (n : ℤ) = b - 1 := by linarith
  constructor
  · rintro (⟨hpar, hn2⟩ | ⟨hpar, hn3⟩)
    · -- odd, good
      rw [hodd hpar] at hAid h5e h5e'
      have hb3 : e + 3 ≤ b := by linarith
      have he7 : 1 ≤ e := by linarith
      have key : 5 * ((b - 3) * (b + 2)) - (3 * t * (b + 2) - -2 * q * (b - 3))
          = 5 * ((b - 3 - e) * (b + 2) + 2 * q) := by
        linear_combination (b + 2) * h5e
      have hP : 0 < (b - 3) * (b + 2) := mul_pos (by linarith) (by linarith)
      have m1 : 0 < t * (b + 2) := mul_pos (by linarith) (by linarith)
      have m2 : 0 ≤ q * (b - 3) := mul_nonneg hq0.le (by linarith)
      have m3 : 0 ≤ (b - 3 - e) * (b + 2) := mul_nonneg (by linarith) (by linarith)
      rw [floor_of b A _ _ (j + 1) hP hAid 0 (by nlinarith) (by nlinarith), add_zero]
      exact hAmod (by linarith) (by linarith)
    · -- even, good
      have hl1 := hL1 hpar
      rw [heven hpar] at hAid h5e h5e'
      have hb3 : e + 4 ≤ b := by linarith
      have he7 : 1 ≤ e := by linarith
      have key : 5 * ((b - 3) * (b + 2)) - (3 * t * (b + 2) - -2 * -q * (b - 3))
          = 5 * ((b - 3 - e) * (b + 2) - 2 * q) := by
        linear_combination (b + 2) * h5e
      have hP : 0 < (b - 3) * (b + 2) := mul_pos (by linarith) (by linarith)
      have m1 : 0 ≤ (3 * t - 2 * q) * (b - 3) := mul_nonneg (by linarith) (by linarith)
      have m3 : 0 ≤ (b - 4 - e) * (b + 2) := mul_nonneg (by linarith) (by linarith)
      rw [floor_of b A _ _ (j + 1) hP hAid 0 (by nlinarith) (by nlinarith), add_zero]
      exact hAmod (by linarith) (by linarith)
  · rintro (⟨hpar, hn1⟩ | ⟨hpar, hn2⟩)
    · -- odd, bad
      rw [hodd hpar] at hAid h5e h5e'
      have hb3 : b = e + 2 := by linarith
      have he7 : 2 ≤ e := by linarith
      have key : 5 * ((b - 3) * (b + 2)) - (3 * t * (b + 2) - -2 * q * (b - 3))
          = 5 * ((b - 3 - e) * (b + 2) + 2 * q) := by
        linear_combination (b + 2) * h5e
      have hP : 0 < (b - 3) * (b + 2) := mul_pos (by linarith) (by linarith)
      have m3 : 0 ≤ (b - 4) * (b + 2) := mul_nonneg (by linarith) (by linarith)
      have hbe : b - 3 - e = -1 := by linarith
      rw [hbe] at key
      rw [floor_of b A _ _ (j + 1) hP hAid 1 (by nlinarith) (by nlinarith)]
      intro hcontra
      have hmod := hAmod (by linarith) (by linarith)
      have h1 : (A + 1 - A) % b = 0 := by
        rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero, hcontra, hmod]
      rw [add_sub_cancel_left, Int.emod_eq_of_lt (by norm_num) (by linarith)] at h1
      exact one_ne_zero h1
    · -- even, bad
      have hl1 := hL1 hpar
      rw [heven hpar] at hAid h5e h5e'
      have hb3 : b = e + 3 := by linarith
      have he7 : 2 ≤ e := by linarith
      have key : 5 * ((b - 3) * (b + 2)) - (3 * t * (b + 2) - -2 * -q * (b - 3))
          = 5 * ((b - 3 - e) * (b + 2) - 2 * q) := by
        linear_combination (b + 2) * h5e
      have hP : 0 < (b - 3) * (b + 2) := mul_pos (by linarith) (by linarith)
      have m3 : 0 ≤ (e - 2) * (e + 5) := mul_nonneg (by linarith) (by linarith)
      have hbe : b - 3 - e = 0 := by linarith
      rw [hbe] at key
      have hPe : (b - 3) * (b + 2) = e * (e + 5) := by rw [hb3]; ring
      rw [floor_of b A _ _ (j + 1) hP hAid 1 (by linarith) (by linarith)]
      intro hcontra
      have hmod := hAmod (by linarith) (by linarith)
      have h1 : (A + 1 - A) % b = 0 := by
        rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero, hcontra, hmod]
      rw [add_sub_cancel_left, Int.emod_eq_of_lt (by norm_num) (by linarith)] at h1
      exact one_ne_zero h1


/-! ### Assembly -/

lemma neg_two_pow_le (j : ℕ) : (-2 : ℤ) ^ j ≤ 2 ^ j := by
  calc (-2 : ℤ) ^ j ≤ |(-2 : ℤ) ^ j| := le_abs_self _
    _ = 2 ^ j := by rw [abs_pow]; norm_num

lemma E_nonneg (j : ℕ) : 0 ≤ E j := by
  have h := E5 j
  have h1 := neg_two_pow_le j
  have h2 := (pow_facts j).2
  linarith

lemma E_pos (j : ℕ) (hj : j ≠ 0) : 0 < E j := by
  have h := E5 j
  have h1 := neg_two_pow_le j
  have h2 : (2 : ℤ) ^ j < 3 ^ j := pow_lt_pow_left₀ (by norm_num) (by norm_num) hj
  linarith

lemma digit0 (k n : ℕ) : digit P0 1 k n =
    ⌊((((n : ℤ) + 1) ^ k : ℤ) : ℚ) /
      (((((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) + 2) : ℤ) : ℚ)⌋ % ((n : ℤ) + 1) := by
  unfold digit
  have hev : P0.eval (n : ℤ) = (((n : ℤ) + 1) - 3) * (((n : ℤ) + 1) + 2) := by
    simp [P0]; ring
  rw [hev]
  push_cast
  rfl

/-- The thresholds: `3` for even `k`, `2` for odd `k`. -/
def ik (k : ℕ) : ℤ := if Even k then 3 else 2

lemma least (k : ℕ) (hk : 3 ≤ k) :
    IsLeast {j : ℤ | ∀ n : ℕ, a P0 1 (k + 1) + (j : ℚ) ≤ (n : ℚ) →
      (digit P0 1 k n : ℚ) = a P0 1 k} (ik k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hj : 2 ≤ j := by omega
  constructor
  · intro n hn
    simp only [a0, Nat.add_sub_cancel] at hn ⊢
    rw [digit0]
    have hn' : E (j + 1) + ik (j + 1) ≤ (n : ℤ) := by exact_mod_cast hn
    have hgood := (core j hj n).1 (by
      unfold ik at hn'
      by_cases hpar : Even (j + 1)
      · rw [if_pos hpar] at hn'
        exact Or.inr ⟨hpar, hn'⟩
      · rw [if_neg hpar] at hn'
        exact Or.inl ⟨Nat.not_even_iff_odd.mp hpar, hn'⟩)
    exact_mod_cast hgood
  · intro z hz
    by_contra hlt
    have hlt' : z < ik (j + 1) := lt_of_not_ge hlt
    have hE0 := E_nonneg (j + 1)
    have hik2 : 2 ≤ ik (j + 1) := by
      unfold ik
      split_ifs <;> norm_num
    have hnb : (((E (j + 1) + ik (j + 1) - 1).toNat : ℕ) : ℤ) = E (j + 1) + ik (j + 1) - 1 :=
      Int.toNat_of_nonneg (by linarith)
    generalize (E (j + 1) + ik (j + 1) - 1).toNat = nb at hnb
    have h := hz nb (by
      simp only [a0, Nat.add_sub_cancel]
      have : E (j + 1) + z ≤ (nb : ℤ) := by rw [hnb]; linarith
      exact_mod_cast this)
    simp only [a0, Nat.add_sub_cancel] at h
    rw [digit0] at h
    refine (core j hj nb).2 ?_ (by exact_mod_cast h)
    unfold ik at hnb
    by_cases hpar : Even (j + 1)
    · rw [if_pos hpar] at hnb
      exact Or.inr ⟨hpar, by linarith⟩
    · rw [if_neg hpar] at hnb
      exact Or.inl ⟨Nat.not_even_iff_odd.mp hpar, by linarith⟩

lemma not_tendsto : ¬ ∃ L : ℝ, Filter.Tendsto (fun k => (ik k : ℝ)) Filter.atTop (nhds L) := by
  rintro ⟨L, hL⟩
  rw [Metric.tendsto_atTop] at hL
  obtain ⟨N, hN⟩ := hL (1 / 2) (by norm_num)
  have h1 := hN (2 * N) (by omega)
  have h2 := hN (2 * N + 1) (by omega)
  have e1 : ik (2 * N) = 3 := by simp [ik]
  have e2 : ik (2 * N + 1) = 2 := by simp [ik]
  rw [e1, Real.dist_eq, abs_lt] at h1
  rw [e2, Real.dist_eq, abs_lt] at h2
  push_cast at h1 h2
  linarith [h1.1, h1.2, h2.1, h2.2]

end OMA.MO508309

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_508309.main) := by
  intro hmain
  refine OMA.MO508309.not_tendsto
    (hmain OMA.MO508309.P0 1 OMA.MO508309.P0_monic ?_ OMA.MO508309.ik ?_)
  · refine Filter.eventually_atTop.mpr ⟨2, fun k hk => ?_⟩
    rw [OMA.MO508309.a0]
    exact_mod_cast OMA.MO508309.E_pos (k - 1) (by omega)
  · exact Filter.eventually_atTop.mpr ⟨3, fun k hk => OMA.MO508309.least k hk⟩
