import OMAStatements.S_mo_209080

namespace D8SignPieces
open OMA.S_mo_209080
lemma signed (a b : ℝ) (h : a^2=b^2) : ∃ σ : Bool,a=sign σ*b := by
  have hh : (a-b)*(a+b)=0 := by nlinarith [h]
  rcases mul_eq_zero.mp hh with hh | hh
  · refine ⟨true,?_⟩
    simpa [sign] using (sub_eq_zero.mp hh)
  · refine ⟨false,?_⟩
    have he : a= -b := by linarith
    simpa [sign] using he

lemma piece_iff {m d : ℕ} (X : Samples m d) : feasible X ↔ ∃ σ τ,signPiece σ τ X := by
  constructor
  · intro h
    choose σ hσ using fun i : Fin (m+1) => signed (firstDiff X i) (firstDiff X 0) (h i 0).1
    choose τ hτ using fun i : Fin (m+1) => signed (secondDiff X i) (secondDiff X 0) (h i 0).2
    exact ⟨σ,τ,fun i => ⟨hσ i,hτ i⟩⟩
  · rintro ⟨σ,τ,h⟩
    have hs (b : Bool) (a : ℝ) : (sign b*a)^2=a^2 := by cases b <;> simp [sign]
    intro i j
    constructor
    · rw [(h i).1,(h j).1,hs,hs]
    · rw [(h i).2,(h j).2,hs,hs]

lemma whole : ∀ (m d : ℕ) (Z : Fin (m+1) → Fin (d+5) → ℝ) (X : Samples m d),
    (feasible X ∧ ∀ Y,feasible Y → objective Z X ≤ objective Z Y) ↔
    (∃ σ τ,signPiece σ τ X) ∧
      ∀ σ τ Y,signPiece σ τ Y → objective Z X ≤ objective Z Y := by
  intro m d Z X
  constructor
  · rintro ⟨hX,hmin⟩
    refine ⟨(piece_iff X).mp hX,?_⟩
    intro σ τ Y hY
    exact hmin Y ((piece_iff Y).mpr ⟨σ,τ,hY⟩)
  · rintro ⟨hX,hmin⟩
    refine ⟨(piece_iff X).mpr hX,?_⟩
    intro Y hY
    obtain ⟨σ,τ,hs⟩ := (piece_iff Y).mp hY
    exact hmin σ τ Y hs
end D8SignPieces
theorem OMA.solution : type_of% @OMA.S_mo_209080.main := D8SignPieces.whole
