import OMAStatements.S_mo_168426

-- Interval quotients for the translation-and-cubing walk.
-- Credit: @zggf-zggf
namespace OMA.R_mo_168426_R2
open scoped BigOperators

private theorem cube_bijective (p : ℕ) [Fact p.Prime] (h3 : p % 3 = 2) :
    Function.Bijective (fun x : ZMod p => x ^ 3) := by
  let e := 2 * (p / 3) + 1
  have he : 3 * e = (p - 1) * 2 + 1 := by dsimp [e]; omega
  have inv (x : ZMod p) : x ^ (3 * e) = x := by
    rw [he, pow_succ]
    by_cases h : x = 0
    · simp [h]
    · rw [pow_mul, ZMod.pow_card_sub_one_eq_one h, one_pow, one_mul]
  constructor
  · intro x y h
    have hh := congrArg (fun z : ZMod p => z ^ e) h
    simpa only [← pow_mul, inv] using hh
  · intro x
    refine ⟨x ^ e, ?_⟩
    change (x ^ e) ^ 3 = x
    rw [← pow_mul, Nat.mul_comm e 3, inv]

private theorem square_bound (a b : ℝ) : a ^ 2 ≤ 2 * (a - b) ^ 2 + 2 * b ^ 2 := by
  nlinarith only [sq_nonneg (a - 2 * b)]

private theorem difference_bound (a b c d : ℝ) :
    (c - d) ^ 2 ≤ 3 * ((a - c) ^ 2 + (a - b) ^ 2 + (b - d) ^ 2) := by
  nlinarith only [sq_nonneg ((c - a) - (a - b)), sq_nonneg ((a - b) - (b - d)),
    sq_nonneg ((b - d) - (c - a))]

/-- The quotient multigraph sends one edge from the block of `x` to the
block of `x ^ 3` for every field element `x`. -/
def H1 : Prop :=
  ∃ B : ℕ, 2 ≤ B ∧ ∃ C : ℝ, 0 < C ∧
    ∀ (p : ℕ) [Fact p.Prime], p % 3 = 2 →
      ∀ g : ZMod p → ℝ, (∑ x, g x) = 0 → (∀ x y : ZMod p, min (x.val / B) (p / B - 1) = min (y.val / B) (p / B - 1) → g x = g y) →
        (∑ x, (g x) ^ 2) ≤ C * ∑ x, (g (x ^ 3) - g x) ^ 2

/-- A mean-zero signal can be approximated by a mean-zero block-constant
signal with squared error controlled by its translation energy. -/
def H2 : Prop :=
  ∀ B : ℕ, 2 ≤ B → ∃ D : ℝ, 0 < D ∧
    ∀ (p : ℕ) [Fact p.Prime], p % 3 = 2 →
      ∀ f : ZMod p → ℝ, (∑ x, f x) = 0 →
        ∃ g : ZMod p → ℝ, (∑ x, g x) = 0 ∧ (∀ x y : ZMod p, min (x.val / B) (p / B - 1) = min (y.val / B) (p / B - 1) → g x = g y) ∧
          (∑ x, (f x - g x) ^ 2) ≤ D * ∑ x, (f (x + 1) - f x) ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_mo_168426.main := by
  intro gap approximation
  classical
  obtain ⟨B, hB, C, hC, hgap⟩ := gap
  obtain ⟨D, hD, happ⟩ := approximation B hB
  refine ⟨(2 + 12 * C) * D + 6 * C, by positivity, ?_⟩
  intro p hp h3 f hf
  obtain ⟨g, hg, hblock, herr⟩ := happ p h3 f hf
  have hgNorm := hgap p h3 g hg hblock
  let H := ∑ x, (f x - g x) ^ 2
  let T := ∑ x, (f (x + 1) - f x) ^ 2
  let Q := ∑ x, (f (x ^ 3) - f x) ^ 2
  let U := ∑ x, (g (x ^ 3) - g x) ^ 2
  let G := ∑ x, (g x) ^ 2
  change H ≤ D * T at herr
  change G ≤ C * U at hgNorm
  have hT : 0 ≤ T := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun x _ => sq_nonneg _
  have reindex := Fintype.sum_bijective (fun x : ZMod p => x ^ 3) (cube_bijective p h3)
    (fun x => (f (x ^ 3) - g (x ^ 3)) ^ 2) (fun x => (f x - g x) ^ 2) (fun _ => rfl)
  have norm_bound : (∑ x, (f x) ^ 2) ≤ 2 * H + 2 * G := by
    calc
      _ ≤ ∑ x, (2 * (f x - g x) ^ 2 + 2 * (g x) ^ 2) :=
        Finset.sum_le_sum fun x _ => square_bound (f x) (g x)
      _ = _ := by simp only [H, G, Finset.sum_add_distrib, ← Finset.mul_sum]
  have cube_bound : U ≤ 3 * (H + Q + H) := by
    calc
      _ ≤ ∑ x, 3 * ((f (x ^ 3) - g (x ^ 3)) ^ 2 +
          (f (x ^ 3) - f x) ^ 2 + (f x - g x) ^ 2) :=
        Finset.sum_le_sum fun x _ => difference_bound (f (x ^ 3)) (f x) (g (x ^ 3)) (g x)
      _ = _ := by simp only [H, Q, ← Finset.mul_sum, Finset.sum_add_distrib, reindex]
  calc
    _ ≤ 2 * H + 2 * G := norm_bound
    _ ≤ 2 * H + 2 * (C * U) := by linarith only [hgNorm]
    _ ≤ 2 * H + 2 * (C * (3 * (H + Q + H))) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left cube_bound hC.le) (show (0 : ℝ) ≤ 2 by positivity))
    _ = (2 + 12 * C) * H + (6 * C) * Q := by ring
    _ ≤ (2 + 12 * C) * (D * T) + (6 * C) * Q :=
      add_le_add (mul_le_mul_of_nonneg_left herr (show 0 ≤ 2 + 12 * C by positivity)) le_rfl
    _ ≤ ((2 + 12 * C) * D + 6 * C) * (T + Q) := by
      nlinarith only [mul_nonneg (show 0 ≤ (2 + 12 * C) * D by positivity) hQ,
        mul_nonneg (show 0 ≤ 6 * C by positivity) hT]
    _ = _ := by simp only [T, Q, Finset.sum_add_distrib]

end OMA.R_mo_168426_R2
