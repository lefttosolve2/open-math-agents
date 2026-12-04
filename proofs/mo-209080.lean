import OMAStatements.S_mo_209080

namespace OMA.P_mo_209080

open OMA.S_mo_209080

private lemma feasible_iff_exists_signPiece {m d : ℕ} (Y : Samples m d) :
    feasible Y ↔ ∃ σ τ, signPiece σ τ Y := by
  constructor
  · intro hY
    classical
    refine ⟨fun i => decide (firstDiff Y i = firstDiff Y 0),
      fun i => decide (secondDiff Y i = secondDiff Y 0), fun i => ?_⟩
    have h0 := hY i 0
    have h1 : firstDiff Y i = firstDiff Y 0 ∨ firstDiff Y i = -firstDiff Y 0 :=
      sq_eq_sq_iff_eq_or_eq_neg.mp h0.1
    have h2 : secondDiff Y i = secondDiff Y 0 ∨ secondDiff Y i = -secondDiff Y 0 :=
      sq_eq_sq_iff_eq_or_eq_neg.mp h0.2
    constructor
    · dsimp only [sign]
      by_cases heq : firstDiff Y i = firstDiff Y 0
      · simp [heq]
      · simp [heq, h1.resolve_left heq]
    · dsimp only [sign]
      by_cases heq : secondDiff Y i = secondDiff Y 0
      · simp [heq]
      · simp [heq, h2.resolve_left heq]
  · rintro ⟨σ, τ, hY⟩ i j
    have hsign_sq : ∀ b : Bool, sign b ^ 2 = 1 := by intro b; cases b <;> simp [sign]
    have hi := hY i
    have hj := hY j
    constructor
    · rw [hi.1, hj.1, mul_pow, mul_pow, hsign_sq, hsign_sq]
    · rw [hi.2, hj.2, mul_pow, mul_pow, hsign_sq, hsign_sq]

theorem solution :
    ∀ (m d : ℕ) (Z : Fin (m + 1) → Fin (d + 5) → ℝ) (X : Samples m d),
      (feasible X ∧ ∀ Y, feasible Y → objective Z X ≤ objective Z Y) ↔
      (∃ σ τ, signPiece σ τ X) ∧
        ∀ σ τ Y, signPiece σ τ Y → objective Z X ≤ objective Z Y := by
  intro m d Z X
  rw [feasible_iff_exists_signPiece X]
  constructor
  · rintro ⟨hX, hmin⟩
    exact ⟨hX, fun σ τ Y hY => hmin Y ((feasible_iff_exists_signPiece Y).mpr ⟨σ, τ, hY⟩)⟩
  · rintro ⟨hX, hmin⟩
    refine ⟨hX, fun Y hY => ?_⟩
    rcases (feasible_iff_exists_signPiece Y).mp hY with ⟨σ, τ, hsp⟩
    exact hmin σ τ Y hsp

end OMA.P_mo_209080

theorem OMA.solution : type_of% @OMA.S_mo_209080.main :=
  OMA.P_mo_209080.solution
