import OMAStatements.S_mo_236244
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_236244.main := by
  intro q b _ hb x d
  have hx : Int.fract x ∈ Set.Ico (0:ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hf : x - ⌊x⌋ = Int.fract x := Int.self_sub_floor x
  refine ⟨?_, fun N => ?_⟩
  · rw [hf]; exact Real.hasSum_ofDigitsTerm_digits _ hb hx
  · intro a
    have h1 := Real.sum_ofDigitsTerm_digits_le (b := b) hx N
    have h2 := Real.le_sum_ofDigitsTerm_digits (b := b) hx N
    constructor
    · show (⌊x⌋:ℝ) + ∑ n ∈ Finset.range N, Real.ofDigitsTerm d n ≤ x
      simp only [d]; linarith
    · show x - ((⌊x⌋:ℝ) + ∑ n ∈ Finset.range N, Real.ofDigitsTerm d n) ≤ ((b:ℝ)⁻¹) ^ N
      simp only [d]; linarith
