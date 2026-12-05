import OMAStatements.S_mo_353944

-- Problem: Strong chains of uncountable functions and cardinal characteristics (mo-353944)
-- Proof: restricting each function of a strong chain to the first omega places is injective,
-- because two members of the chain agree on only finitely many places where the later one is
-- at most the earlier one. So kappa embeds into the functions from the naturals to omega_1,
-- a set of cardinality aleph_1 ^ aleph_0 = continuum. The second claim is the case kappa = aleph_2.

open Cardinal Ordinal

namespace OMA.P_mo_353944

theorem key (κ : Cardinal.{0})
    (f : Set.Iio κ.ord → Set.Iio (ω₁ : Ordinal.{0}) → Set.Iio (ω₁ : Ordinal.{0}))
    (h : ∀ α β : Set.Iio κ.ord, α < β →
        {ξ : Set.Iio (ω₁ : Ordinal.{0}) | f β ξ ≤ f α ξ}.Finite) : κ ≤ 𝔠 := by
  have hlt : ∀ n : ℕ, ((n : ℕ) : Ordinal.{0}) < ω₁ := fun n =>
    (Ordinal.natCast_lt_omega0 n).trans (Ordinal.omega0_lt_omega_one)
  let e : ℕ → Set.Iio (ω₁ : Ordinal.{0}) := fun n => ⟨(n : Ordinal), hlt n⟩
  have he : Function.Injective e := fun m n hmn => by
    have := congrArg Subtype.val hmn
    exact Nat.cast_injective this
  let g : Set.Iio κ.ord → (ℕ → Set.Iio (ω₁ : Ordinal.{0})) := fun α n => f α (e n)
  have aux : ∀ α β : Set.Iio κ.ord, α < β → g α ≠ g β := by
    intro α β hαβ heq
    have hsub : Set.range e ⊆ {ξ : Set.Iio (ω₁ : Ordinal.{0}) | f β ξ ≤ f α ξ} := by
      rintro _ ⟨n, rfl⟩
      have := congrFun heq n
      exact le_of_eq this.symm
    exact (Set.infinite_range_of_injective he) ((h α β hαβ).subset hsub)
  have hg : Function.Injective g := by
    intro α β hαβ
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt' | hlt'
    · exact aux α β hlt' hαβ
    · exact aux β α hlt' hαβ.symm
  have h1 : #(Set.Iio κ.ord) ≤ #(ℕ → Set.Iio (ω₁ : Ordinal.{0})) :=
    Cardinal.mk_le_of_injective hg
  have h2 : #(Set.Iio κ.ord) = Cardinal.lift.{1} κ := by
    rw [Cardinal.mk_Iio_ordinal, Cardinal.card_ord]
  have h3 : #(ℕ → Set.Iio (ω₁ : Ordinal.{0})) ≤ Cardinal.lift.{1} (𝔠 : Cardinal.{0}) := by
    have hω : #(Set.Iio (ω₁ : Ordinal.{0})) = Cardinal.lift.{1} (ℵ₁ : Cardinal.{0}) := by
      rw [Cardinal.mk_Iio_ordinal, Ordinal.card_omega]
    rw [Cardinal.mk_arrow, hω]
    simp only [Cardinal.mk_eq_aleph0, Cardinal.lift_aleph0, Cardinal.lift_lift,
      Cardinal.lift_continuum]
    calc Cardinal.lift.{1} (ℵ₁ : Cardinal.{0}) ^ (ℵ₀ : Cardinal.{1})
        ≤ Cardinal.lift.{1} (𝔠 : Cardinal.{0}) ^ (ℵ₀ : Cardinal.{1}) :=
          Cardinal.power_le_power_right (Cardinal.lift_le.mpr Cardinal.aleph_one_le_continuum)
      _ = (𝔠 : Cardinal.{1}) ^ (ℵ₀ : Cardinal.{1}) := by rw [Cardinal.lift_continuum]
      _ = 𝔠 := Cardinal.continuum_power_aleph0
  have h4 : Cardinal.lift.{1} κ ≤ Cardinal.lift.{1} (𝔠 : Cardinal.{0}) := h2 ▸ h1.trans h3
  exact Cardinal.lift_le.mp h4

theorem final :
    (∀ (κ : Cardinal.{0})
      (f : Set.Iio κ.ord → Set.Iio (ω₁ : Ordinal.{0}) → Set.Iio (ω₁ : Ordinal.{0})),
      (∀ α β : Set.Iio κ.ord, α < β →
        {ξ : Set.Iio (ω₁ : Ordinal.{0}) | f β ξ ≤ f α ξ}.Finite) →
      κ ≤ 𝔠) ∧
    (∀ f : Set.Iio (ω_ 2 : Ordinal.{0}) → Set.Iio (ω₁ : Ordinal.{0}) →
        Set.Iio (ω₁ : Ordinal.{0}),
      (∀ α β : Set.Iio (ω_ 2 : Ordinal.{0}), α < β →
        {ξ : Set.Iio (ω₁ : Ordinal.{0}) | f β ξ ≤ f α ξ}.Finite) →
      (𝔠 : Cardinal.{0}) ≠ ℵ₁) := by
  refine ⟨key, ?_⟩
  intro f hf hc
  have hord : (ℵ_ 2 : Cardinal.{0}).ord = (ω_ 2 : Ordinal.{0}) := Cardinal.ord_aleph 2
  have h2 : (ℵ_ 2 : Cardinal.{0}) ≤ 𝔠 := by
    refine key (ℵ_ 2) (fun α => f ⟨α.1, hord ▸ α.2⟩) ?_
    intro α β hαβ
    exact hf ⟨α.1, hord ▸ α.2⟩ ⟨β.1, hord ▸ β.2⟩ hαβ
  rw [hc] at h2
  have : (ℵ₁ : Cardinal.{0}) < ℵ_ 2 := by
    exact Cardinal.aleph_lt_aleph.mpr (by norm_num)
  exact absurd h2 (not_le.mpr this)

end OMA.P_mo_353944

theorem OMA.solution : type_of% @OMA.S_mo_353944.main := by
  exact OMA.P_mo_353944.final
