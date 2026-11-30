import OMAStatements.S_mo_209080

open OMA.S_mo_209080

private theorem split_signs {m d : ℕ} (X : Samples m d) :
    feasible X ↔ ∃ σ τ, signPiece σ τ X := by
  constructor
  · intro h
    classical
    let σ (i : Fin (m + 1)) : Bool := decide (firstDiff X i = firstDiff X 0)
    let τ (i : Fin (m + 1)) : Bool := decide (secondDiff X i = secondDiff X 0)
    refine ⟨σ, τ, fun i => ⟨?_, ?_⟩⟩
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h i 0).1 with hi | hi
      · simp [σ, sign, hi]
      · by_cases he : firstDiff X i = firstDiff X 0
        · simp [σ, sign, he]
        · simpa [σ, sign, he] using hi
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h i 0).2 with hi | hi
      · simp [τ, sign, hi]
      · by_cases he : secondDiff X i = secondDiff X 0
        · simp [τ, sign, he]
        · simpa [τ, sign, he] using hi
  · rintro ⟨σ, τ, h⟩ i j
    have hs (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]
    constructor
    · rw [(h i).1, (h j).1, mul_pow, mul_pow, hs, hs]
    · rw [(h i).2, (h j).2, mul_pow, mul_pow, hs, hs]

theorem OMA.solution : type_of% @OMA.S_mo_209080.main := by
  intro m d Z X
  simp_rw [split_signs]
  constructor
  · rintro ⟨hX, hmin⟩
    exact ⟨hX, fun σ τ Y hY => hmin Y ⟨σ, τ, hY⟩⟩
  · rintro ⟨hX, hmin⟩
    refine ⟨hX, ?_⟩
    rintro Y ⟨σ, τ, hY⟩
    exact hmin σ τ Y hY
