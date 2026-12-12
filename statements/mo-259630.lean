import Mathlib

/-!
# Certified shooting for y'' = y² − x, y(0)=0, y(x) ∼ √x

Source: https://mathoverflow.net/questions/259630 (user1337)
Credit: @asternberg

The question asks for a high precision numerical method for both slopes.
A bracket is validated by finite-time exits, with a different exit at each end.
The method works in either orientation and at arbitrary precision.
For the shooting flow only, truncate outside a large box after x=4 to
continue past otherwise possible blowups. The selected trajectory solves
the unmodified equation. Continuity of finite-time shots in the initial
slope is the usual IVP input. One may hold the shots constant in the
parameter outside the proposed bracket.
-/

namespace OMA.S_mo_259630

open Set Filter Real
open scoped Topology

noncomputable def force (x w : ℝ) :=
  (if x ≤ 4 then w else min (x+1) (max 0 w)) ^ 2 - x

def shots (l r : ℝ) (Y V : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ≥ 4, Continuous (fun a => Y a x)) ∧
  ∀ a ∈ Icc l r, Y a 0 = 0 ∧ V a 0 = a ∧ |Y a 4 - √4| ≤ 1 ∧
    ∀ x ≥ 0, HasDerivAt (Y a) (V a x) x ∧ HasDerivAt (V a) (force x (Y a x)) x

def solves (a : ℝ) (y v : ℝ → ℝ) : Prop :=
  y 0 = 0 ∧ v 0 = a ∧
  (∀ x ≥ 0, HasDerivAt y (v x) x ∧ HasDerivAt v (y x ^ 2 - x) x) ∧
  Tendsto (fun x => y x / √x) atTop (𝓝 1)

theorem main : ∀ l r : ℝ, ∀ Y V : ℝ → ℝ → ℝ, shots l r Y V →
    (∃ a ∈ Icc l r, ∃ x ≥ 4, Y a x < √x - 1) →
    (∃ a ∈ Icc l r, ∃ x ≥ 4, √x + 1 < Y a x) →
    ∃ a ∈ Icc l r, solves a (Y a) (V a) ∧ (∀ x ≥ 4, |Y a x - √x| ≤ 1) ∧
      |a - (l+r)/2| ≤ (r-l)/2 := by
  sorry

end OMA.S_mo_259630
