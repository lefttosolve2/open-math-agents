import OMAStatements.S_mo_23134
import Mathlib

-- Problem mo-23134: the continued fraction of √(n²+1) is [n; 2n, 2n, ...] for every n ≥ 1.
-- Upstream: statements/mo-23134.lean (declaration OMA.S_mo_23134.main)
--
-- With x = √(n²+1): ⌊x⌋ = n, and y := (x - n)⁻¹ = x + n has ⌊y⌋ = 2n and fract y = x - n,
-- so the continued fraction algorithm is periodic with period 1 from the first step on.


theorem OMA.solution : type_of% @OMA.S_mo_23134.main := by
  intro n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set x : ℝ := Real.sqrt ((n : ℝ) ^ 2 + 1) with hx
  have hx2 : x ^ 2 = (n : ℝ) ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hlo : (n : ℝ) < x := by nlinarith
  have hhi : x < (n : ℝ) + 1 := by nlinarith
  have hfx : ⌊x⌋ = (n : ℤ) := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  have hfract : Int.fract x = x - n := by
    rw [Int.fract, hfx]; push_cast; ring
  have hinv : (x - n)⁻¹ = x + n := by
    have hne : x - n ≠ 0 := by linarith
    field_simp
    nlinarith
  set y : ℝ := x + n with hy
  have hfy : ⌊y⌋ = 2 * (n : ℤ) := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  have hfracty : Int.fract y = x - n := by
    rw [Int.fract, hfy]; push_cast; ring
  have hfx0 : Int.fract x ≠ 0 := by rw [hfract]; linarith
  have hfy0 : Int.fract y ≠ 0 := by rw [hfracty]; linarith
  have hyinv : (Int.fract y)⁻¹ = y := by rw [hfracty, hinv]
  have hxinv : (Int.fract x)⁻¹ = y := by rw [hfract, hinv]
  have hyhead : (GenContFract.of y).s.get? 0 = some ⟨1, 2 * (n : ℝ)⟩ := by
    have := GenContFract.of_s_head hfy0
    rw [Stream'.Seq.head] at this
    rw [this, hyinv, hfy]
    push_cast
    rfl
  have hyall : ∀ k : ℕ, (GenContFract.of y).s.get? k = some ⟨1, 2 * (n : ℝ)⟩ := by
    intro k
    induction k with
    | zero => exact hyhead
    | succ k ih => rw [GenContFract.of_s_succ, hyinv, ih]
  refine ⟨?_, ?_⟩
  · rw [GenContFract.of_h_eq_floor, hfx]; rfl
  · intro k
    cases k with
    | zero =>
      have := GenContFract.of_s_head hfx0
      rw [Stream'.Seq.head] at this
      rw [this, hxinv, hfy]
      push_cast
      rfl
    | succ k => rw [GenContFract.of_s_succ, hxinv, hyall k]
