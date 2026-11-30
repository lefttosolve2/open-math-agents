import Mathlib

/-!
# The product fiber sum of the sphere times a torus with the four-torus

MathOverflow question 475255, by Jeremy, and answer 475268.
https://mathoverflow.net/a/475268

Remove the open northern hemisphere times the two-torus from the first
summand. In the second summand remove the interior of a parametrized disk
in the first torus factor, times the second torus factor. The standard
product gluing uses equatorial disk coordinates and fixes the shared torus.
The resulting fiber sum is homeomorphic to the four-torus.
-/

namespace OMA.S_mo_475255

open Set Topology

def sqRadius (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2 ^ 2

abbrev Disk := {p : ℝ × ℝ // sqRadius p ≤ 1}
abbrev SphereTwo := {p : (ℝ × ℝ) × ℝ // sqRadius p.1 + p.2 ^ 2 = 1}
abbrev South := {s : SphereTwo // s.val.2 ≤ 0}
abbrev TorusTwo := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)
abbrev Outside (e : Disk → TorusTwo) :=
  {p : TorusTwo // p ∉ interior (range e)}

def diskProject (s : South) : Disk :=
  ⟨s.val.val.1, by nlinarith [s.val.property, sq_nonneg s.val.val.2]⟩

def seam (e : Disk → TorusTwo) :
    ((South × TorusTwo) ⊕ (Outside e × TorusTwo)) →
    ((South × TorusTwo) ⊕ (Outside e × TorusTwo)) → Prop
  | .inl (s, t), .inr (p, u) =>
      s.val.val.2 = 0 ∧ e (diskProject s) = p.val ∧ t = u
  | _, _ => False

theorem main :
    ∀ (e : Disk → TorusTwo), IsClosedEmbedding e →
      frontier (range e) = e '' {p | sqRadius p.val = 1} →
      Nonempty (Quotient (Relation.EqvGen.setoid (seam e)) ≃ₜ TorusTwo × TorusTwo) := by
  sorry

end OMA.S_mo_475255
