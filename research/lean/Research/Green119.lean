import Research.Green119.Certificates.First107

/-!
# The blue endpoint after a fixed gap at 119

In the progression 89, 91, …, 117, the positions from 109 on are in the blue
gap. The point 93 is blue because 93, 106, 119 would otherwise be a red
triple. The nine other positions include a first red point. A checked
certificate rules out every endpoint counterexample for each possible first
point. The original four-way case split on colors near 119 is due to
@minimumnz, and the bitmask propagation method follows Michael Siebert.
-/

namespace Green119

private def candidates : List Nat := [89, 91, 95, 97, 99, 101, 103, 105, 107]

private def caseChain (earlier : List Nat) : List Nat → Prop
  | [] => True
  | p :: tail => FirstRedCase earlier p ∧ caseChain (earlier ++ [p]) tail

private theorem applyCases (r : Coloring) (fixed : FixedCells r) (noThree : NoRedThree r)
    (noFifteen : NoBlueFifteen r) (earlier remaining : List Nat) :
    caseChain earlier remaining → (∀ q ∈ earlier, r (Fin.ofNat 217 q) = false) →
      (∃ q ∈ remaining, r (Fin.ofNat 217 q) = true) → BlueEndpoint r := by
  induction remaining generalizing earlier with
  | nil =>
    rintro _ _ ⟨q, hq, _⟩
    simp at hq
  | cons p tail ih =>
    rintro ⟨here, later⟩ blues ⟨q, hq, red⟩
    by_cases hp : r (Fin.ofNat 217 p) = true
    · exact here r fixed blues hp noThree noFifteen
    apply ih (earlier ++ [p]) later
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact blues x hx
      · have eq : x = p := by simpa using hx
        subst x
        exact Bool.eq_false_iff.mpr hp
    · rcases List.mem_cons.mp hq with e | h
      · subst q
        exact False.elim (hp red)
      · exact ⟨q, h, red⟩

private theorem redCandidate (r : Coloring) (fixed : FixedCells r)
    (noThree : NoRedThree r) (noFifteen : NoBlueFifteen r) :
    ∃ q ∈ candidates, r (Fin.ofNat 217 q) = true := by
  by_contra none
  have blue (q : Nat) (hq : q ∈ candidates) : r (Fin.ofNat 217 q) = false :=
    Bool.eq_false_iff.mpr (fun h => none ⟨q, hq, h⟩)
  have blue93 : r (Fin.ofNat 217 93) = false := by
    apply Bool.eq_false_iff.mpr
    intro hr
    apply noThree (Fin.ofNat 217 93) (Fin.ofNat 217 13) (by decide) (by decide)
    intro t
    fin_cases t
    · exact hr
    · exact fixed.red106
    · exact fixed.red119
  apply noFifteen (Fin.ofNat 217 89) (Fin.ofNat 217 2) (by decide) (by decide)
  intro t
  fin_cases t
  · exact blue 89 (by decide)
  · exact blue 91 (by decide)
  · exact blue93
  · exact blue 95 (by decide)
  · exact blue 97 (by decide)
  · exact blue 99 (by decide)
  · exact blue 101 (by decide)
  · exact blue 103 (by decide)
  · exact blue 105 (by decide)
  · exact blue 107 (by decide)
  · exact fixed.blueGap 109 (by decide) (by decide)
  · exact fixed.blueGap 111 (by decide) (by decide)
  · exact fixed.blueGap 113 (by decide) (by decide)
  · exact fixed.blueGap 115 (by decide) (by decide)
  · exact fixed.blueGap 117 (by decide) (by decide)

/-- With 106, 119 and 120 red and 108 through 118 blue, some difference from
1 through 15 gives fourteen blue predecessors of 217. -/
theorem blue_progression_ending_at_217 (r : Coloring) (fixed : FixedCells r)
    (noThree : NoRedThree r) (noFifteen : NoBlueFifteen r) : BlueEndpoint r := by
  have cases : caseChain [] candidates :=
    ⟨Certificates.first89, Certificates.first91, Certificates.first95,
     Certificates.first97, Certificates.first99, Certificates.first101,
     Certificates.first103, Certificates.first105, Certificates.first107, trivial⟩
  exact applyCases r fixed noThree noFifteen [] candidates cases (by simp)
    (redCandidate r fixed noThree noFifteen)

end Green119
