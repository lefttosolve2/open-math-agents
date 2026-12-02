import OMAStatements.S_mo_148816
import Mathlib

/-!
First part: with `c = 1/p`, `μ^{*(n+1)} - c = (μ^{*n} - c) ∗ (μ - c)` because both laws have total mass `1`,
and `ℓ¹` norms are submultiplicative under convolution, so `‖μ^{*n} - c‖₁ ≤ ‖μ - c‖₁ ^ n` for `n ≥ 1`
(`μ^{*1} = μ`). Second part: on `ℤ/2ℤ` the law `(1/2 + δ, 1/2 - δ)` has `n`-th convolution power
`(1/2 + (2δ)^n/2, 1/2 - (2δ)^n/2)`, by induction.
-/

open OMA.S_mo_148816 in
theorem OMA.solution : type_of% @OMA.S_mo_148816.main := by
  constructor
  · intro p _ μ hμ hsum
    have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
    have shift : ∀ (f : ZMod p → ℝ) (y : ZMod p), ∑ x, f (x - y) = ∑ x, f x :=
      fun f y => Equiv.sum_comp (Equiv.subRight y) f
    have mass : ∀ n, ∑ x, lawSum μ n x = 1 := by
      intro n
      induction n with
      | zero => simp [lawSum]
      | succ n ih =>
        show ∑ x, conv (lawSum μ n) μ x = 1
        simp only [conv]
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, shift μ, hsum, mul_one]
        exact ih
    have dev : ∀ n x, lawSum μ (n + 1) x - 1 / (p : ℝ) =
        ∑ y, (lawSum μ n y - 1 / (p : ℝ)) * (μ (x - y) - 1 / (p : ℝ)) := by
      intro n x
      have h1 : ∑ y : ZMod p, μ (x - y) = 1 := (Equiv.sum_comp (Equiv.subLeft x) μ).trans hsum
      have e : ∀ y : ZMod p, (lawSum μ n y - 1 / (p : ℝ)) * (μ (x - y) - 1 / (p : ℝ)) =
          lawSum μ n y * μ (x - y) - 1 / (p : ℝ) * lawSum μ n y - 1 / (p : ℝ) * μ (x - y) +
            1 / (p : ℝ) * (1 / (p : ℝ)) := fun y => by ring
      simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, mass n, h1,
        Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      show conv (lawSum μ n) μ x - 1 / (p : ℝ) = _
      unfold OMA.S_mo_148816.conv
      field_simp
      ring
    have hS0 : 0 ≤ ∑ x, |μ x - 1 / (p : ℝ)| := Finset.sum_nonneg fun x _ => abs_nonneg _
    have step : ∀ n, ∑ x, |lawSum μ (n + 1) x - 1 / (p : ℝ)| ≤
        (∑ x, |lawSum μ n x - 1 / (p : ℝ)|) * ∑ x, |μ x - 1 / (p : ℝ)| := by
      intro n
      calc ∑ x, |lawSum μ (n + 1) x - 1 / (p : ℝ)|
          = ∑ x, |∑ y, (lawSum μ n y - 1 / (p : ℝ)) * (μ (x - y) - 1 / (p : ℝ))| :=
            Finset.sum_congr rfl fun x _ => by rw [dev n x]
        _ ≤ ∑ x, ∑ y, |lawSum μ n y - 1 / (p : ℝ)| * |μ (x - y) - 1 / (p : ℝ)| :=
            Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans
              (le_of_eq (Finset.sum_congr rfl fun y _ => abs_mul _ _))
        _ = ∑ y, ∑ x, |lawSum μ n y - 1 / (p : ℝ)| * |μ (x - y) - 1 / (p : ℝ)| := Finset.sum_comm
        _ = ∑ y, |lawSum μ n y - 1 / (p : ℝ)| * ∑ x, |μ x - 1 / (p : ℝ)| :=
            Finset.sum_congr rfl fun y _ => by
              rw [← Finset.mul_sum, shift (fun z => |μ z - 1 / (p : ℝ)|) y]
        _ = (∑ x, |lawSum μ n x - 1 / (p : ℝ)|) * ∑ x, |μ x - 1 / (p : ℝ)| :=
            (Finset.sum_mul _ _ _).symm
    have L1 : ∀ x, lawSum μ 1 x = μ x := by
      intro x
      show conv (lawSum μ 0) μ x = μ x
      simp [conv, lawSum, Pi.single_apply]
    have key : ∀ n, 1 ≤ n → ∑ x, |lawSum μ n x - 1 / (p : ℝ)| ≤ (∑ x, |μ x - 1 / (p : ℝ)|) ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        rw [pow_one]
        exact le_of_eq (Finset.sum_congr rfl fun x _ => by rw [L1])
      | succ n hn ih =>
        exact (step n).trans ((mul_le_mul_of_nonneg_right ih hS0).trans_eq (pow_succ _ _).symm)
    intro n hn
    show (∑ x, |lawSum μ n x - 1 / (p : ℝ)|) / 2 ≤ (2 * ((∑ x, |μ x - 1 / (p : ℝ)|) / 2)) ^ n / 2
    rw [show 2 * ((∑ x, |μ x - 1 / (p : ℝ)|) / 2) = ∑ x, |μ x - 1 / (p : ℝ)| by ring]
    linarith [key n hn]
  · intro δ hδ0 hδ1
    have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    obtain ⟨μ, hμ0, hμ1⟩ : ∃ μ : ZMod 2 → ℝ, μ 0 = 1 / 2 + δ ∧ μ 1 = 1 / 2 - δ :=
      ⟨fun x => if x = 0 then 1 / 2 + δ else 1 / 2 - δ, if_pos rfl, if_neg h01.symm⟩
    have hun : ∀ x : ZMod 2, unif 2 x = 1 / 2 := fun x => by norm_num [unif]
    have tv2 : ∀ f g : ZMod 2 → ℝ, tv f g = (|f 0 - g 0| + |f 1 - g 1|) / 2 := fun f g => by
      unfold OMA.S_mo_148816.tv
      rw [hu, Finset.sum_pair h01]
    have conv2 : ∀ (f g : ZMod 2 → ℝ) (x : ZMod 2), conv f g x = f 0 * g (x - 0) + f 1 * g (x - 1) :=
      fun f g x => by
        unfold OMA.S_mo_148816.conv
        rw [hu, Finset.sum_pair h01]
    have s00 : (0 : ZMod 2) - 0 = 0 := by decide
    have s01 : (0 : ZMod 2) - 1 = 1 := by decide
    have s10 : (1 : ZMod 2) - 0 = 1 := by decide
    have s11 : (1 : ZMod 2) - 1 = 0 := by decide
    have key : ∀ n, lawSum μ n 0 = 1 / 2 + (2 * δ) ^ n / 2 ∧ lawSum μ n 1 = 1 / 2 - (2 * δ) ^ n / 2 := by
      intro n
      induction n with
      | zero =>
        constructor
        · simp [lawSum]
          norm_num
        · simp [lawSum, h01.symm]
      | succ n ih =>
        obtain ⟨a, b⟩ := ih
        constructor
        · show conv (lawSum μ n) μ 0 = _
          rw [conv2, s00, s01, a, b, hμ0, hμ1, pow_succ]
          ring
        · show conv (lawSum μ n) μ 1 = _
          rw [conv2, s10, s11, a, b, hμ0, hμ1, pow_succ]
          ring
    refine ⟨μ, ?_, ?_, ?_, ?_⟩
    · intro x
      have hx : x = 0 ∨ x = 1 := by revert x; decide
      rcases hx with rfl | rfl
      · rw [hμ0]; linarith
      · rw [hμ1]; linarith
    · rw [hu, Finset.sum_pair h01, hμ0, hμ1]
      ring
    · rw [tv2, hun, hun, hμ0, hμ1, show (1 : ℝ) / 2 + δ - 1 / 2 = δ by ring,
        show (1 : ℝ) / 2 - δ - 1 / 2 = -δ by ring, abs_neg, abs_of_nonneg hδ0]
      ring
    · intro n
      obtain ⟨a, b⟩ := key n
      have hpow : 0 ≤ (2 * δ) ^ n / 2 := div_nonneg (pow_nonneg (mul_nonneg zero_le_two hδ0) n) zero_le_two
      rw [tv2, hun, hun, a, b, show (1 : ℝ) / 2 + (2 * δ) ^ n / 2 - 1 / 2 = (2 * δ) ^ n / 2 by ring,
        show (1 : ℝ) / 2 - (2 * δ) ^ n / 2 - 1 / 2 = -((2 * δ) ^ n / 2) by ring, abs_neg,
        abs_of_nonneg hpow]
      ring
