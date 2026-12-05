import OMAStatements.S_mo_353944
import Mathlib

open Cardinal Ordinal

lemma strong_chain_ord (o : Ordinal.{0})
    (f : Set.Iio o → Set.Iio (ω₁ : Ordinal.{0}) → Set.Iio (ω₁ : Ordinal.{0}))
    (h : ∀ α β : Set.Iio o, α < β →
      {ξ : Set.Iio (ω₁ : Ordinal.{0}) | f β ξ ≤ f α ξ}.Finite) :
    o.card ≤ 𝔠 := by
  let q : ℕ → Set.Iio (ω₁ : Ordinal.{0}) := fun n => ⟨(n : Ordinal), by
    have hi : (0 : Ordinal.{0}) < (1 : Ordinal.{0}) := by norm_num
    have ho : (ω : Ordinal) < ω₁ := by
      simpa using (Ordinal.omega_strictMono hi)
    exact (Ordinal.natCast_lt_omega0 n).trans ho⟩
  let g : Set.Iio o → (ℕ → Set.Iio (ω₁ : Ordinal.{0})) := fun α n => f α (q n)
  have hq : Function.Injective q := by
    intro m n e
    have ee : (m : Ordinal) = (n : Ordinal) := congrArg Subtype.val e
    exact_mod_cast ee
  have hg : Function.Injective g := by
    intro α β e
    by_contra hn
    rcases lt_or_gt_of_ne hn with hab | hba
    · have hs := h α β hab
      have hsub : Set.range q ⊆ {ξ : Set.Iio (ω₁ : Ordinal) | f β ξ ≤ f α ξ} := by
        rintro ξ ⟨n, rfl⟩
        have he := congrFun e n
        change f α (q n) = f β (q n) at he
        exact le_of_eq he.symm
      exact hs.not_infinite ((Set.infinite_range_of_injective hq).mono hsub)
    · have hs := h β α hba
      have hsub : Set.range q ⊆ {ξ : Set.Iio (ω₁ : Ordinal) | f α ξ ≤ f β ξ} := by
        rintro ξ ⟨n, rfl⟩
        have he := congrFun e n
        change f α (q n) = f β (q n) at he
        exact le_of_eq he
      exact hs.not_infinite ((Set.infinite_range_of_injective hq).mono hsub)
  have hm : Cardinal.mk (Set.Iio o) ≤ Cardinal.mk (ℕ → Set.Iio (ω₁ : Ordinal)) :=
    Cardinal.mk_le_of_injective hg
  have hp : (ℵ_ 1 : Cardinal.{1}) ^ ℵ₀ ≤ (𝔠 : Cardinal.{1}) := by
    calc
      (ℵ_ 1 : Cardinal.{1}) ^ ℵ₀ ≤ (𝔠 : Cardinal.{1}) ^ ℵ₀ :=
        Cardinal.power_le_power_right Cardinal.aleph_one_le_continuum
      _ = (𝔠 : Cardinal.{1}) := Cardinal.continuum_power_aleph0
  have hfun : Cardinal.mk (ℕ → Set.Iio (ω₁ : Ordinal)) ≤ Cardinal.lift (𝔠 : Cardinal.{0}) := by
    simpa using hp
  have hm' : Cardinal.lift o.card ≤ Cardinal.mk (ℕ → Set.Iio (ω₁ : Ordinal)) := by
    simpa [Cardinal.mk_Iio_ordinal] using hm
  have hh : Cardinal.lift o.card ≤ Cardinal.lift (𝔠 : Cardinal.{0}) := hm'.trans hfun
  exact (Cardinal.lift_le).mp hh

theorem OMA.solution : type_of% @OMA.S_mo_353944.main := by
  constructor
  · intro κ f h
    simpa using (strong_chain_ord κ.ord f h)
  · intro f h
    have hc : (ω_ 2 : Ordinal).card ≤ 𝔠 := strong_chain_ord (ω_ 2) f h
    intro he
    have hc' : (ℵ_ 2 : Cardinal.{0}) ≤ ℵ_ 1 := by simpa [he] using hc
    exact (not_le_of_gt (Cardinal.aleph_lt_aleph.mpr (by norm_num))) hc'
