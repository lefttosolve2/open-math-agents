import OMAStatements.S_opg_complexity_of_square_root_sum

/-!
# Reduction `opg-complexity-of-square-root-sum.R1`

Reduces the general square-root sum decision problem to instances with strictly positive radicands
by filtering out zero entries (`l.filter (fun a => a != 0)`), which leaves the sum of square roots
unchanged since `√0 = 0`.
-/

namespace OMA.R_opg_complexity_of_square_root_sum_R1

private lemma sum_sqrt_filter_ne_zero (l : List ℕ) :
    ((l.filter (fun a => a != 0)).map fun a => Real.sqrt (a : ℝ)).sum =
      (l.map fun a => Real.sqrt (a : ℝ)).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      by_cases ha : a = 0
      · subst ha
        simpa using ih
      · have hne : (a != 0) = true := bne_iff_ne.mpr ha
        simpa [hne] using ih

/-- Polynomial-time decidability of the square-root sum problem restricted to positive radicands. -/
def H1 : Prop :=
  ∃ answer : ℕ × List ℕ → Bool,
    (∀ input : ℕ × List ℕ, (∀ a ∈ input.2, 0 < a) →
      (answer input = true ↔ OMA.S_opg_complexity_of_square_root_sum.BelowThreshold input)) ∧
    Nonempty
      (Turing.TM2ComputableInPolyTime
        OMA.S_opg_complexity_of_square_root_sum.encodeInstance (fun b : Bool => [b]) answer)

/-- Preprocessing away zero radicands preserves polynomial-time computability under
`encodeInstance`. -/
def H2 : Prop :=
  ∀ g : ℕ × List ℕ → Bool,
    Nonempty
      (Turing.TM2ComputableInPolyTime
        OMA.S_opg_complexity_of_square_root_sum.encodeInstance (fun b : Bool => [b]) g) →
    Nonempty
      (Turing.TM2ComputableInPolyTime
        OMA.S_opg_complexity_of_square_root_sum.encodeInstance (fun b : Bool => [b])
        (fun p : ℕ × List ℕ => g (p.1, p.2.filter (fun a => a != 0))))

theorem main : H1 → H2 → type_of% @OMA.S_opg_complexity_of_square_root_sum.main := by
  intro h1 h2
  rcases h1 with ⟨g, hg_pos, hg_poly⟩
  refine ⟨fun p => g (p.1, p.2.filter (fun a => a != 0)), ?_, h2 g hg_poly⟩
  intro ⟨t, l⟩
  have hpos : ∀ a ∈ l.filter (fun a => a != 0), 0 < a := by
    intro a ha
    exact Nat.pos_of_ne_zero (bne_iff_ne.mp (List.mem_filter.mp ha).2)
  rw [hg_pos (t, l.filter (fun a => a != 0)) hpos]
  simp only [OMA.S_opg_complexity_of_square_root_sum.BelowThreshold, sum_sqrt_filter_ne_zero]

end OMA.R_opg_complexity_of_square_root_sum_R1
