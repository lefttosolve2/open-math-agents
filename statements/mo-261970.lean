import Mathlib

namespace OMA.S_mo_261970

open Set InnerProductSpace

/-! https://mathoverflow.net/questions/261970
Does removing a pluripolar set preserve connectedness without assuming the set is closed?
The equivalence keeps track of the original open set, which itself must be connected
for its complement of the exceptional set to be connected. Plurisubharmonicity is
upper semicontinuity and subharmonic comparison on complex lines, allowing an identically
minus-infinity restriction on a line. Pluripolarity is the local definition using a
nonidentically minus-infinity witness on a ball. The local witness can be bounded above
by zero by shrinking the ball and subtracting a constant.
The MathOverflow page had comments but no posted answer.
Credit: @mjkang-estrella
-/

abbrev Space (n : ℕ) := Fin n → ℂ

def line {n : ℕ} (p v : Space n) (z : ℂ) := p + z • v

def PlurisubharmonicOn {n : ℕ} (u : Space n → WithBot ℝ) (D : Set (Space n)) : Prop :=
  UpperSemicontinuousOn u D ∧
  ∀ (p v : Space n), v ≠ 0 → ∀ W : Set ℂ, IsOpen W → IsCompact (closure W) →
    MapsTo (line p v) (closure W) D → ∀ h : ℂ → ℝ,
    ContinuousOn h (closure W) → HarmonicOnNhd h W →
    (∀ z ∈ frontier W, u (line p v z) ≤ (h z : WithBot ℝ)) →
    ∀ z ∈ W, u (line p v z) ≤ (h z : WithBot ℝ)

def Pluripolar {n : ℕ} (F : Set (Space n)) : Prop :=
  ∀ x ∈ F, ∃ R : ℝ, 0 < R ∧ ∃ u : Space n → WithBot ℝ,
    PlurisubharmonicOn u (Metric.ball x R) ∧
    (∀ w ∈ Metric.ball x R, u w ≤ (0 : WithBot ℝ)) ∧
    (∃ w ∈ Metric.ball x R, u w ≠ ⊥) ∧
    ∀ w ∈ Metric.ball x R, w ∈ F → u w = ⊥

theorem main : ∀ (n : ℕ) (Ω F : Set (Space n)), IsOpen Ω → Bornology.IsBounded Ω →
    Pluripolar F → (IsConnected (Ω \ F) ↔ IsConnected Ω) := by
  sorry

end OMA.S_mo_261970
