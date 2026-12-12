import Mathlib

/-!
# Poincaré constants on non-convex three-dimensional domains

Source https://mathoverflow.net/questions/290554 (alby).
Lozio

The question asks for results on the optimal constant. We give a lower
bound in terms of any finite family of disjoint transverse slabs and
the volumes of two separated chambers, and specialize to an explicit
connected non-convex family in a fixed box.

We use the mean-subtracted L² Poincaré inequality on H¹, the version
where narrow passages matter. Allowing an arbitrary subtractive constant
gives exactly the mean-subtracted inequality by least squares. The
Dirichlet inequality on H¹₀ is a different problem. Coordinates have
product Lebesgue measure and the gradient has Euclidean squared norm.
-/

namespace OMA.S_mo_290554

open MeasureTheory Set
open scoped ENNReal

abbrev Space := ℝ × ℝ × ℝ

/-- Absolute continuity on almost all coordinate lines, in integral form.
Here line p s replaces the corresponding coordinate of p by s. -/
def OnLines (Ω : Set Space) (u g : Space → ℝ) (line : Space → ℝ → Space) : Prop :=
  ∀ᵐ p ∂volume.restrict Ω, ∀ s t : ℝ, s ≤ t →
    (∀ v ∈ Icc s t, line p v ∈ Ω) →
      IntervalIntegrable (fun v => g (line p v)) volume s t ∧
      u (line p t) - u (line p s) = ∫ v in s..t, g (line p v)

/-- ACL representative of a Sobolev function with square-integrable
function and three square-integrable partial derivatives. -/
def Sobolev (Ω : Set Space) (u f g h : Space → ℝ) : Prop :=
  MemLp u 2 (volume.restrict Ω) ∧ MemLp f 2 (volume.restrict Ω) ∧
  MemLp g 2 (volume.restrict Ω) ∧ MemLp h 2 (volume.restrict Ω) ∧
  OnLines Ω u f (fun p t => (t,p.2)) ∧
  OnLines Ω u g (fun p t => (p.1,t,p.2.2)) ∧
  OnLines Ω u h (fun p t => (p.1,p.2.1,t))

/-- K is admissible in the squared inequality. -/
def Admits (Ω : Set Space) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ u f g h : Space → ℝ, Sobolev Ω u f g h →
    ∃ c : ℝ, (∫ x in Ω, (u x - c)^2) ≤ K * ∫ x in Ω, ((f x)^2 + (g x)^2 + (h x)^2)

/-- Square of the optimal constant, infinite if there is no finite bound. -/
noncomputable def bestSq (Ω : Set Space) : ℝ≥0∞ :=
  ⨅ K : {K : ℝ // Admits Ω K}, ENNReal.ofReal K.val

def slab (l r : ℝ) : Set Space := Prod.fst ⁻¹' Ioc l r

def dumbbell (ε : ℝ) : Set Space :=
  (Ioo (-2) 2 ×ˢ Ioo (-ε) ε ×ˢ Ioo (-ε) ε) ∪
  (Ioo (-2) (-1) ×ˢ Ioo (-1) 1 ×ˢ Ioo (-1) 1) ∪
  (Ioo 1 2 ×ˢ Ioo (-1) 1 ×ˢ Ioo (-1) 1)

theorem main :
    (∀ Ω : Set Space, IsOpen Ω → Bornology.IsBounded Ω →
      ∀ A B : Set Space, MeasurableSet A → MeasurableSet B →
      A ⊆ Ω → B ⊆ Ω → 0 < volume.real A → 0 < volume.real B →
      ∀ n : ℕ, 0 < n → ∀ l r : Fin n → ℝ,
      (∀ i, l i < r i) →
      (∀ i j, i ≠ j → Disjoint (Ioc (l i) (r i)) (Ioc (l j) (r j))) →
      (∀ i, ∀ p ∈ A, p.1 ≤ l i) → (∀ i, ∀ p ∈ B, r i ≤ p.1) →
      (∀ i, 0 < volume.real (Ω ∩ slab (l i) (r i))) →
      ENNReal.ofReal (volume.real A * volume.real B / (volume.real A + volume.real B) *
        ∑ i, (r i - l i)^2 / volume.real (Ω ∩ slab (l i) (r i))) ≤ bestSq Ω) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      IsOpen (dumbbell ε) ∧ IsConnected (dumbbell ε) ∧
      dumbbell ε ⊆ (Ioo (-2) 2 ×ˢ Ioo (-1) 1 ×ˢ Ioo (-1) 1) ∧
      ¬ Convex ℝ (dumbbell ε) ∧ ENNReal.ofReal (1 / ε^2) ≤ bestSq (dumbbell ε) := by
  sorry

end OMA.S_mo_290554
