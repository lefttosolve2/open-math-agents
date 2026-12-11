import Clip
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

def IsCut (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ) (x : Plane) : Prop :=
  ∃ i j : Fin 3, i ≠ j ∧ x = cutPoint b t i j

private theorem cuts_of_two_gaps (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (h0 : ∀ i, 0 < t i) (h1 : ∀ i, t i < 1)
    (_pair : ∀ i j, i ≠ j → t i+t j ≤ 1) {a c d : Fin 3}
    (hac : a ≠ c) (had : a ≠ d) (hcd : c ≠ d)
    (gac : t a+t c < 1) (gad : t a+t d < 1) :
    ∃ v : Fin 5 → Plane, Function.Injective v ∧ ∀ i, IsCut b t (v i) := by
  let v : Fin 5 → Plane := ![cutPoint b t a c, cutPoint b t c a, cutPoint b t a d,
    cutPoint b t d a, cutPoint b t c d]
  refine ⟨v,?_,?_⟩
  · intro i j he
    have ea := congrArg (b.coord a) he
    have ec := congrArg (b.coord c) he
    have ed := congrArg (b.coord d) he
    have ha := h0 a
    have hc := h0 c
    have hd := h0 d
    have ha1 := h1 a
    have hc1 := h1 c
    have hd1 := h1 d
    fin_cases i <;> fin_cases j <;> first | rfl | (
      simp [v,cut_coord,hac,had,hcd,Ne.symm hac,Ne.symm had,Ne.symm hcd] at ea ec ed
      <;> linarith)
  · intro i
    fin_cases i <;> first
      | exact ⟨a,c,hac,rfl⟩ | exact ⟨c,a,Ne.symm hac,rfl⟩ | exact ⟨a,d,had,rfl⟩
      | exact ⟨d,a,Ne.symm had,rfl⟩ | exact ⟨c,d,hcd,rfl⟩

theorem five_distinct_cuts (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (h0 : ∀ i, 0 < t i) (h1 : ∀ i, t i < 1) (hi : Function.Injective t)
    (pair : ∀ i j, i ≠ j → t i+t j ≤ 1) :
    ∃ v : Fin 5 → Plane, Function.Injective v ∧ ∀ i, IsCut b t (v i) := by
  have ab := pair 0 1 (by decide)
  have ac := pair 0 2 (by decide)
  have bc := pair 1 2 (by decide)
  have ne01 := hi.ne (show (0 : Fin 3) ≠ 1 by decide)
  have ne02 := hi.ne (show (0 : Fin 3) ≠ 2 by decide)
  have ne12 := hi.ne (show (1 : Fin 3) ≠ 2 by decide)
  by_cases g : t 0+t 1 < 1
  · by_cases g' : t 0+t 2 < 1
    · exact cuts_of_two_gaps b t h0 h1 pair (by decide : (0:Fin 3) ≠ 1)
        (by decide : (0:Fin 3) ≠ 2) (by decide) g g'
    · apply cuts_of_two_gaps b t h0 h1 pair (by decide : (1:Fin 3) ≠ 0)
        (by decide : (1:Fin 3) ≠ 2) (by decide) (by linarith)
      by_contra! h
      exact ne01 (by linarith)
  · apply cuts_of_two_gaps b t h0 h1 pair (by decide : (2:Fin 3) ≠ 0)
        (by decide : (2:Fin 3) ≠ 1) (by decide)
    · by_contra! h; exact ne12 (by linarith)
    · by_contra! h; exact ne02 (by linarith)

end TriLower
