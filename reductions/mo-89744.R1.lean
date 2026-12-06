import OMAStatements.S_mo_89744

-- Reduction mo-89744.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_89744_R1

open OMA.S_mo_89744

def H1 : Prop := ∀ (X : Type*) [MetricSpace X] [CompactSpace X], (∀ (D : Closeds X) (x : X),
      @Measurable _ _ (germ D) (borel ℝ) (fun f : C(X, ℝ) => f x) ↔ x ∈ D)

def H2 : Prop := ∀ (X : Type*) [MetricSpace X] [CompactSpace X], (∃ e : Closeds X ≃o germFamily X, ∀ D, (e D).val = germ D)

def H3 : Prop := ∀ (X : Type*) [MetricSpace X] [CompactSpace X], (∀ D : Closeds X, germ D = ⨅ r : Ioi (0 : ℝ),
      germ ⟨Metric.cthickening r D.carrier, Metric.isClosed_cthickening⟩)

def H4 : Prop := ∀ (X : Type*) [MetricSpace X] [CompactSpace X], germ (⊤ : Closeds X) = borel C(X, ℝ) ∧ (∀ M : Set (MeasurableSpace C(X, ℝ)),
      (∀ E, MeasurableSet[sInf M] E ↔ ∀ m ∈ M, MeasurableSet[m] E) ∧
      sSup M = MeasurableSpace.generateFrom {E | ∃ m ∈ M, MeasurableSet[m] E}) ∧ (Nonempty X → ∃ a b c : MeasurableSpace C(X, ℝ),
      a ≤ borel C(X, ℝ) ∧ b ≤ borel C(X, ℝ) ∧ c ≤ borel C(X, ℝ) ∧
      a ⊓ (b ⊔ c) ≠ (a ⊓ b) ⊔ (a ⊓ c))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_89744.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_89744_R1
