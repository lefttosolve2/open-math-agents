import Mathlib
/-! # Uniqueness of localic analogue of Radon-Nikodym derivatives
https://mathoverflow.net/questions/261561
-/
namespace OMA.S_mo_261561
open MeasureTheory Set
structure Val (L : Type*) [Order.Frame L] where
  m : L → ℝ
  mono : Monotone m
  bot : m ⊥ = 0
  top : m ⊤ = 1
  modlaw : ∀ x y, m (x ⊔ y) + m (x ⊓ y) = m x + m y
  cont : ∀ s : Set L, s.Nonempty → DirectedOn (· ≤ ·) s → m (sSup s) = sSup (m '' s)
/-- Inverse images of the generating rays of the extended nonnegative lower reals. -/
structure Cuts (L : Type*) [Order.Frame L] where
  ray : ℝ → L
  anti : Antitone ray
  neg : ∀ t < 0, ray t = ⊤
  rounded : ∀ t, ray t = ⨆ s : {s : ℝ // t < s}, ray s
noncomputable def profile {L : Type*} [Order.Frame L] (μ : Val L) (f : Cuts L) (u : L) (t : ℝ) : ℝ := if 0 < t then μ.m (u ⊓ f.ray t) else 0
noncomputable def mass {L : Type*} [Order.Frame L] (μ : Val L) (f : Cuts L) (u : L) : ℝ := ∫ t, profile μ f u t

theorem main : ∀ (L : Type*) [Order.Frame L] (μ : Val L),
  (∀ u v, μ.m u = μ.m (u ⊓ v) → u ≤ v) → ∀ f g : Cuts L,
  (∀ u, Integrable (profile μ f u)) → (∀ u, Integrable (profile μ g u)) →
  mass μ f ⊤ = 1 → mass μ g ⊤ = 1 → (∀ u, mass μ f u = mass μ g u) → f = g := by sorry
end OMA.S_mo_261561
