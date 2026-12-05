import OMAStatements.S_mo_361276
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

namespace OMA.P_mo_361276

open Real

/-- Explicit formula for the `k`-th iterate of `y ↦ (y / a)^(1/b)` on `(0, ∞)`. -/
private lemma iterate_g {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ (k : ℕ) (x : ℝ), 0 < x →
      ((fun y : ℝ => (y / a) ^ (1 / b))^[k] x) =
        a ^ (-(∑ j ∈ Finset.range k, (1 / b) ^ (j + 1))) * x ^ ((1 / b) ^ k) := by
  intro k
  induction k with
  | zero =>
    intro x _
    simp
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply', ih x hx]
    set S := ∑ j ∈ Finset.range k, (1 / b) ^ (j + 1)
    have h1 : a ^ (-S) * x ^ ((1 / b) ^ k) / a = a ^ (-S - 1) * x ^ ((1 / b) ^ k) := by
      have ha_ne : a ≠ 0 := ne_of_gt ha
      rw [mul_div_right_comm, show a ^ (-S) / a = a ^ (-S) * a ^ (-1 : ℝ) by
        rw [div_eq_mul_inv, Real.rpow_neg_one]]
      rw [← Real.rpow_add ha]
      ring_nf
    rw [h1, Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos ha _))
      (le_of_lt (Real.rpow_pos_of_pos hx _))]
    rw [← Real.rpow_mul (le_of_lt ha), ← Real.rpow_mul (le_of_lt hx)]
    rw [Finset.sum_range_succ]
    have hexp1 : (-S - 1) * (1 / b) = -(S + (1 / b) ^ (k + 1)) := by
      have hmul : S * (1 / b) = ∑ j ∈ Finset.range k, (1 / b) ^ (j + 2) := by
        dsimp only [S]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← pow_succ]
      have hshift : ∑ j ∈ Finset.range (k + 1), (1 / b) ^ (j + 1) =
          (1 / b) + ∑ j ∈ Finset.range k, (1 / b) ^ (j + 2) := by
        rw [Finset.sum_range_succ', add_comm]
        simp only [zero_add, pow_one]
      have hshift' : S + (1 / b) ^ (k + 1) =
          (1 / b) + ∑ j ∈ Finset.range k, (1 / b) ^ (j + 2) := by
        dsimp only [S]
        rw [← Finset.sum_range_succ, hshift]
      calc (-S - 1) * (1 / b)
          = -(S * (1 / b) + 1 / b) := by ring
        _ = -((1 / b) + ∑ j ∈ Finset.range k, (1 / b) ^ (j + 2)) := by rw [hmul]; ring
        _ = -(S + (1 / b) ^ (k + 1)) := by rw [← hshift']
    rw [hexp1, ← pow_succ]

theorem solution :
    ∀ n : ℕ, 1 ≤ n → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ b ^ (n + 1) - b ^ n - 1 = 0 ∧
      (∀ x : ℝ, 0 < x → (a * x ^ b / a) ^ (1 / b) = x) ∧
      (∀ y : ℝ, 0 < y → a * ((y / a) ^ (1 / b)) ^ b = y) ∧
      ∀ x : ℝ, 0 < x →
        HasDerivAt (fun t : ℝ => a * t ^ b) ((fun y : ℝ => (y / a) ^ (1 / b))^[n] x) x := by
  intro n hn
  let P : ℝ → ℝ := fun t => t ^ (n + 1) - t ^ n - 1
  have hPcont : ContinuousOn P (Set.Icc (1 : ℝ) 2) := by
    dsimp only [P]; fun_prop
  have hP1 : P 1 = -1 := by dsimp only [P]; norm_num
  have hP2 : 0 ≤ P 2 := by
    dsimp only [P]
    have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have h2 : (2 : ℝ) ^ (n + 1) - (2 : ℝ) ^ n = (2 : ℝ) ^ n := by rw [pow_succ]; ring
    linarith
  have h0mem : (0 : ℝ) ∈ Set.Icc (P 1) (P 2) := ⟨by linarith, hP2⟩
  obtain ⟨b, hbIcc, hPb⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hPcont h0mem
  have hbpos : 0 < b := lt_of_lt_of_le zero_lt_one hbIcc.1
  have hbne : b ≠ 0 := ne_of_gt hbpos
  have hb_eq : b ^ (n + 1) - b ^ n - 1 = 0 := hPb
  -- From b^(n+1) - b^n = 1, we get b - 1 = (1/b)^n!
  have hbm1 : b - 1 = (1 / b) ^ n := by
    have h1 : b ^ n * (b - 1) = 1 := by
      have : b ^ (n + 1) = b ^ n * b := pow_succ b n
      linarith
    have hbn_ne : b ^ n ≠ 0 := pow_ne_zero n hbne
    rw [one_div, inv_pow]
    exact eq_inv_of_mul_eq_one_right (by linarith)
  set S : ℝ := ∑ j ∈ Finset.range n, (1 / b) ^ (j + 1)
  have hSnonneg : 0 ≤ S := Finset.sum_nonneg fun j _ => by positivity
  have h1Spos : 0 < 1 + S := by linarith
  let a : ℝ := b ^ (-(1 / (1 + S)))
  have hapos : 0 < a := Real.rpow_pos_of_pos hbpos _
  have hane : a ≠ 0 := ne_of_gt hapos
  refine ⟨a, b, hapos, hbpos, hb_eq, ?_, ?_, ?_⟩
  · intro x hx
    rw [mul_div_cancel_left₀ _ hane, ← Real.rpow_mul (le_of_lt hx),
      mul_one_div_cancel hbne, Real.rpow_one]
  · intro y hy
    rw [← Real.rpow_mul (le_of_lt (div_pos hy hapos)),
      one_div_mul_cancel hbne, Real.rpow_one, mul_div_cancel₀ _ hane]
  · intro x hx
    have hderiv : HasDerivAt (fun t : ℝ => a * t ^ b) (a * (b * x ^ (b - 1))) x :=
      (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).const_mul a
    rw [iterate_g hapos hbpos n x hx]
    have hcoeff : a * b = a ^ (-S) := by
      have ha1S : a ^ (1 + S) = b⁻¹ := by
        dsimp only [a]
        rw [← Real.rpow_mul (le_of_lt hbpos)]
        have hexp : -(1 / (1 + S)) * (1 + S) = -1 := by
          field_simp [ne_of_gt h1Spos]
        rw [hexp, Real.rpow_neg_one]
      have haS : a * a ^ S = b⁻¹ := by
        rw [← ha1S, Real.rpow_add hapos, Real.rpow_one]
      have hmul : a * b * a ^ S = 1 := by
        calc a * b * a ^ S = (a * a ^ S) * b := by ring
          _ = b⁻¹ * b := by rw [haS]
          _ = 1 := inv_mul_cancel₀ hbne
      have haS_ne : a ^ S ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hapos S)
      rw [Real.rpow_neg (le_of_lt hapos)]
      exact eq_inv_of_mul_eq_one_left hmul
    convert hderiv using 1
    rw [← hbm1, ← mul_assoc, hcoeff]

end OMA.P_mo_361276

theorem OMA.solution : type_of% @OMA.S_mo_361276.main :=
  OMA.P_mo_361276.solution
