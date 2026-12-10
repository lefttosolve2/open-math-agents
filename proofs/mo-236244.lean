import OMAStatements.S_mo_236244
import Mathlib

/-!
Write y = fract x, which lies in [0, 1). The base-b digit series of y sums to y = x - ⌊x⌋
(Real.hasSum_ofDigitsTerm_digits), and the partial sums satisfy
y - b⁻¹ ^ N ≤ partial sum ≤ y, which gives both truncation bounds.
-/

theorem OMA.solution : type_of% @OMA.S_mo_236244.main := by
  intro q b _ hb
  dsimp only
  have hy : Int.fract (q : ℝ) ∈ Set.Ico 0 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have h3 := Int.self_sub_floor (q : ℝ)
  refine ⟨?_, fun N => ?_⟩
  · rw [h3]
    exact Real.hasSum_ofDigitsTerm_digits _ hb hy
  · have h1 := Real.sum_ofDigitsTerm_digits_le (b := b) hy N
    have h2 := Real.le_sum_ofDigitsTerm_digits (b := b) hy N
    constructor <;> linarith
