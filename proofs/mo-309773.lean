import OMAStatements.S_mo_309773
import Mathlib

/-!
The map b = (c, x) ↦ (c, [x]) is linear. It is injective because d₀.range ∩ X = 0, and
surjective because every closed y splits as y = d₀ a + x with x ∈ X, and then x is closed
(d₁ ∘ d₀ = 0) and has the same class as y.
-/

theorem OMA.solution : type_of% @OMA.S_mo_309773.main := by
  intro k A₀ A₁ A₂ _ _ _ _ _ _ _ d₀ d₁ hd X hX
  let φ : LinearMap.ker (OMA.S_mo_309773.barD k A₁ A₂ d₁ X) →ₗ[k]
      (k × ((LinearMap.ker d₁) ⧸ OMA.S_mo_309773.boundaries k A₀ A₁ A₂ d₀ d₁)) :=
    { toFun := fun b =>
        (b.val.1, Submodule.Quotient.mk (⟨(b.val.2 : A₁), b.property⟩ : LinearMap.ker d₁))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective φ := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro b hb
    have h1 : b.val.1 = 0 := congrArg Prod.fst hb
    have h2 : Submodule.Quotient.mk (p := OMA.S_mo_309773.boundaries k A₀ A₁ A₂ d₀ d₁)
        (⟨(b.val.2 : A₁), b.property⟩ : LinearMap.ker d₁) = 0 := congrArg Prod.snd hb
    rw [Submodule.Quotient.mk_eq_zero] at h2
    have h3 : (b.val.2 : A₁) ∈ LinearMap.range d₀ := h2
    have h4 := Submodule.disjoint_def.mp hX.disjoint _ h3 b.val.2.2
    exact Subtype.ext (Prod.ext h1 (Subtype.ext h4))
  have hsurj : Function.Surjective φ := by
    rintro ⟨c, q⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hy : (y : A₁) ∈ LinearMap.range d₀ ⊔ X := by
      rw [hX.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨r, hr, x, hx, hrx⟩ := Submodule.mem_sup.mp hy
    obtain ⟨a, rfl⟩ := LinearMap.mem_range.mp hr
    have hda : d₁ (d₀ a) = 0 := LinearMap.congr_fun hd a
    have hdx : d₁ x = 0 := by
      have := y.2
      rw [LinearMap.mem_ker, ← hrx, map_add, hda, zero_add] at this
      exact this
    refine ⟨⟨(c, ⟨x, hx⟩), hdx⟩, ?_⟩
    refine Prod.ext rfl ((Submodule.Quotient.eq _).mpr ?_)
    show x - (y : A₁) ∈ LinearMap.range d₀
    rw [← hrx]
    exact ⟨-a, by rw [map_neg]; abel⟩
  exact ⟨LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩, fun _ => rfl⟩
