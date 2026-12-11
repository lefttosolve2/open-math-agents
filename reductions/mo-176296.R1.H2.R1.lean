import OMAReductions.R_mo_176296_R1

-- Reduction mo-176296.R1.H2.R1 of step mo-176296.R1.H2
-- Credit: @survexman

namespace OMA.R_mo_176296_R1_H2_R1

/-!
The mixed-characteristic case splits into two parts.
1. Lift the characteristic-`p` side to characteristic zero.
2. Apply the equal-characteristic common cover.
Hypothesis H1 is the equal-characteristic statement, stated as in `mo-176296.R1`.
Hypothesis H2 says: every Noetherian domain of positive characteristic is a quotient of a
Noetherian domain of characteristic zero.
-/

/-- Two Noetherian domains of the same characteristic with a common residue
field at nonzero maximal ideals admit surjections from one Noetherian domain. -/
def H1 : Prop :=
  ∀ (A B K : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [CommRing B] [IsDomain B] [IsNoetherianRing B] [Field K],
    ringChar A = ringChar B → ∀ (a : A →+* K) (b : B →+* K),
    Function.Surjective a → Function.Surjective b → ¬ Function.Injective a → ¬ Function.Injective b →
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : IsNoetherianRing D)
      (f : D →+* A) (g : D →+* B), Function.Surjective f ∧ Function.Surjective g

/-- Every Noetherian domain of positive characteristic is a quotient of a Noetherian
domain of characteristic zero. -/
def H2 : Prop :=
  ∀ (B : Type) [CommRing B] [IsDomain B] [IsNoetherianRing B], ringChar B ≠ 0 →
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : IsNoetherianRing D) (f : D →+* B),
      ringChar D = 0 ∧ Function.Surjective f

/-- A domain of positive characteristic has the same characteristic as any field it maps to. -/
theorem ringChar_eq_of_hom {R K : Type} [CommRing R] [IsDomain R] [Field K]
    (r : R →+* K) (h : ringChar R ≠ 0) : ringChar K = ringChar R := by
  have hp : (ringChar R).Prime := by
    rcases CharP.char_is_prime_or_zero R (ringChar R) with hp | hp
    · exact hp
    · exact absurd hp h
  have hK : ((ringChar R : ℕ) : K) = 0 := by
    rw [← map_natCast r, ringChar.Nat.cast_ringChar, map_zero]
  have hdvd : ringChar K ∣ ringChar R := ringChar.dvd hK
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | h1
  · exact absurd h1 (CharP.ringChar_ne_one)
  · exact h1

/-- Precomposing with a surjection keeps non-injectivity. -/
theorem not_injective_comp {X Y Z : Type} {g : Y → Z} {f : X → Y}
    (hf : Function.Surjective f) (hg : ¬ Function.Injective g) :
    ¬ Function.Injective (g ∘ f) := by
  intro h
  apply hg
  intro x y hxy
  obtain ⟨x', rfl⟩ := hf x
  obtain ⟨y', rfl⟩ := hf y
  exact congrArg f (h hxy)

theorem main : H1 → H2 → OMA.R_mo_176296_R1.H2 := by
  intro h1 h2 A B K _ _ _ _ _ _ _ hchar a b ha hb hna hnb
  by_cases hA : ringChar A = 0
  · have hB : ringChar B ≠ 0 := fun hB => hchar (hA.trans hB.symm)
    obtain ⟨D₀, _, _, _, π, hD₀, hπ⟩ := h2 B hB
    obtain ⟨D, _, _, _, f, g, hf, hg⟩ :=
      h1 A D₀ K (hA.trans hD₀.symm) a (b.comp π) ha (hb.comp hπ) hna
        (by simpa only [RingHom.coe_comp] using not_injective_comp hπ hnb)
    exact ⟨D, inferInstance, inferInstance, inferInstance, f, π.comp g, hf, hπ.comp hg⟩
  · by_cases hB : ringChar B = 0
    · obtain ⟨D₀, _, _, _, π, hD₀, hπ⟩ := h2 A hA
      obtain ⟨D, _, _, _, f, g, hf, hg⟩ :=
        h1 D₀ B K (hD₀.trans hB.symm) (a.comp π) b (ha.comp hπ) hb
          (by simpa only [RingHom.coe_comp] using not_injective_comp hπ hna) hnb
      exact ⟨D, inferInstance, inferInstance, inferInstance, π.comp f, g, hπ.comp hf, hg⟩
    · exact absurd ((ringChar_eq_of_hom a hA).symm.trans (ringChar_eq_of_hom b hB)) hchar

end OMA.R_mo_176296_R1_H2_R1
