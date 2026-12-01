import FormalConjectures.Wikipedia.HajosConjecture

/-! Reduction of the open `k = 5 ∨ k = 6` Hajós cases into the two independent
topological-minor cases.  The `K₅` and `K₆` statements have different proof literature and can
be attacked in parallel. -/

namespace OMA.R_HajosConjecture_hajos_conjecture_variants_five_six_R1

open SimpleGraph HajosConjecture

/-- Every graph of chromatic number at least `5` contains a subdivision of `K₅`. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    (5 : ℕ∞) ≤ G.chromaticNumber → ContainsSubdivision (completeGraph (Fin 5)) G

/-- Every graph of chromatic number at least `6` contains a subdivision of `K₆`. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    (6 : ℕ∞) ≤ G.chromaticNumber → ContainsSubdivision (completeGraph (Fin 6)) G

theorem main : H1 → H2 →
    type_of% @HajosConjecture.hajos_conjecture.variants.five_six := by
  intro h5 h6 V _inst G k hk hchrom
  rcases hk with rfl | rfl
  · exact h5 G hchrom
  · exact h6 G hchrom

end OMA.R_HajosConjecture_hajos_conjecture_variants_five_six_R1
