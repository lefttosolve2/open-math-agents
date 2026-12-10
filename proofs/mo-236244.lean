import OMAStatements.S_mo_236244

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_236244.main := by
  intro q b inst hb x d
  have hx : Int.fract x ∈ Set.Ico 0 1 :=
    ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  constructor
  · exact Real.hasSum_ofDigitsTerm_digits (Int.fract x) hb hx
  · intro N a
    have h₁ : (∑ n ∈ Finset.range N, Real.ofDigitsTerm d n) ≤ x - ⌊x⌋ :=
      Real.sum_ofDigitsTerm_digits_le (b := b) hx N
    have h₂ : (x - ⌊x⌋) - ((b : ℝ)⁻¹) ^ N ≤
        ∑ n ∈ Finset.range N, Real.ofDigitsTerm d n :=
      Real.le_sum_ofDigitsTerm_digits (b := b) hx N
    dsimp only [a]
    constructor
    · linarith only [h₁]
    · linarith only [h₂]
