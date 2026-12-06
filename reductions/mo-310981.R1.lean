import OMAStatements.S_mo_310981

-- Reduction mo-310981.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_310981_R1

open OMA.S_mo_310981

def H1 : Prop := (∀ (w : Point → ℝ) (p q r : Point), cross p q r ≠ 0 →
      ∀ o : Point, o = weightedCenter w p q r ↔
        powerDistance w o p = powerDistance w o q ∧
        powerDistance w o p = powerDistance w o r)

def H2 : Prop := (∀ (P : Set Point) (w : Point → ℝ) (p q o : Point), p ≠ q →
      o ∈ dualEdge P w p q →
      (∀ r ∈ P, 0 ≤ cross p q r) →
      (∃ r ∈ P, 0 < cross p q r ∧ powerDistance w o p = powerDistance w o r) →
      dualEdge P w p q = line o (outerNormal p q) '' Set.Ici 0)

def H3 : Prop := (∀ (P : Set Point) (w : Point → ℝ) (p q o : Point),
      (∀ t : ℝ, 0 ≤ t → line o (outerNormal p q) t ∈ dualEdge P w p q) →
      ∀ r ∈ P, 0 ≤ cross p q r)

def H4 : Prop := (∀ (o d l u : Point), l.1 ≤ u.1 → l.2 ≤ u.2 →
      (∀ t : ℝ, t ∈ clipped o d l u ↔ 0 ≤ t ∧ inBox l u (line o d t)) ∧
      (∀ t : ℝ, t ∈ boundaryTimes o d l u ↔
        0 ≤ t ∧ onBoxBoundary l u (line o d t))) ∧ (∀ (w : Point → ℝ) (m p r : Point),
      powerDistance w m p ≤ powerDistance w m r ↔
      2 * (m.1 * r.1 + m.2 * r.2) +
        (powerDistance w m p - sqNorm m) ≤ sqNorm r - w r)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_310981.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_310981_R1
