import OMAStatements.S_mo_353944

open Cardinal Ordinal

theorem OMA.strongChain_card_le (o : Ordinal.{0})
    (f : Set.Iio o → Set.Iio (ω₁ : Ordinal.{0}) → Set.Iio (ω₁ : Ordinal.{0}))
    (hf : ∀ α β : Set.Iio o, α < β →
      {ξ : Set.Iio (ω₁ : Ordinal.{0}) | f β ξ ≤ f α ξ}.Finite) :
    o.card ≤ 𝔠 := by
  have hlt : ∀ n : ℕ, ((n : Ordinal.{0})) < (ω₁ : Ordinal.{0}) := fun n =>
    (Ordinal.natCast_lt_omega0 n).trans omega0_lt_omega_one
  let e : ℕ → Set.Iio (ω₁ : Ordinal.{0}) := fun n => ⟨(n : Ordinal.{0}), hlt n⟩
  have he : Function.Injective e := by
    intro m n h
    have : ((m : Ordinal.{0})) = (n : Ordinal.{0}) := congrArg Subtype.val h
    exact_mod_cast this
  let g : Set.Iio o → (ℕ → Set.Iio (ω₁ : Ordinal.{0})) := fun α n => f α (e n)
  have key : ∀ α β : Set.Iio o, α < β → g α ≠ g β := by
    intro α β hab hg
    apply Set.infinite_range_of_injective he
    apply (hf α β hab).subset
    rintro _ ⟨n, rfl⟩
    have := congrFun hg n
    show f β (e n) ≤ f α (e n)
    exact le_of_eq (this.symm)
  have hg : Function.Injective g := by
    intro α β h
    rcases lt_trichotomy α β with hab | hab | hab
    · exact absurd h (key α β hab)
    · exact hab
    · exact absurd h.symm (key β α hab)
  have h1 := Cardinal.mk_le_of_injective hg
  rw [Cardinal.mk_Iio_ordinal, Cardinal.mk_arrow, Cardinal.mk_Iio_ordinal,
    Ordinal.card_omega] at h1
  simp only [Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_lift] at h1
  have h2 : Cardinal.lift.{1} (ℵ₁ : Cardinal.{0}) ^ ℵ₀ ≤ Cardinal.lift.{1} (𝔠 : Cardinal.{0}) := by
    calc Cardinal.lift.{1} (ℵ₁ : Cardinal.{0}) ^ ℵ₀
        ≤ Cardinal.lift.{1} (𝔠 : Cardinal.{0}) ^ ℵ₀ :=
          Cardinal.power_le_power_right (Cardinal.lift_le.2 aleph_one_le_continuum)
      _ = Cardinal.lift.{1} (𝔠 : Cardinal.{0}) := by
          rw [← Cardinal.lift_aleph0.{1, 0}, ← Cardinal.lift_power, continuum_power_aleph0]
  exact Cardinal.lift_le.1 (h1.trans h2)

theorem OMA.solution : type_of% @OMA.S_mo_353944.main := by
  refine ⟨?_, ?_⟩
  · intro κ f hf
    have := OMA.strongChain_card_le κ.ord f hf
    rwa [Cardinal.card_ord] at this
  · intro f hf hc
    have h := OMA.strongChain_card_le (ω_ 2) f hf
    rw [Ordinal.card_omega, hc] at h
    have : (ℵ_ 1 : Cardinal.{0}) < ℵ_ 2 := Cardinal.aleph_lt_aleph.2 (by norm_num)
    exact absurd h (not_le.2 this)
