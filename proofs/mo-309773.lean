import OMAStatements.S_mo_309773
open OMA.S_mo_309773

theorem OMA.solution : type_of% @OMA.S_mo_309773.main := by
  intro k A₀ A₁ A₂ _ _ _ _ _ _ _ d₀ d₁ hd X hX
  let K := LinearMap.ker (barD k A₁ A₂ d₁ X)
  let Z := LinearMap.ker d₁
  let B := boundaries k A₀ A₁ A₂ d₀ d₁
  let g : K →ₗ[k] Z :=
    ((X.subtype.comp (LinearMap.snd k k X)).comp K.subtype).codRestrict Z
      (fun b => b.property)
  let L : K →ₗ[k] (k × (Z ⧸ B)) :=
    ((LinearMap.fst k k X).comp K.subtype).prod (B.mkQ.comp g)
  have hclosed (a : A₁) (ha : a ∈ d₀.range) : d₁ a = 0 := by
    obtain ⟨v, rfl⟩ := ha
    exact LinearMap.congr_fun hd v
  have hinj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro b hb
    change L b = 0 at hb
    have h₁ : b.val.1 = 0 := congrArg Prod.fst hb
    have h₂ : B.mkQ (g b) = 0 := congrArg Prod.snd hb
    change (Submodule.Quotient.mk (g b) : Z ⧸ B) = 0 at h₂
    have hgb : g b ∈ B := by
      simpa only [Submodule.Quotient.mk_eq_zero] using h₂
    have hex : (b.val.2 : A₁) ∈ d₀.range := hgb
    have hx : (b.val.2 : A₁) ∈ (⊥ : Submodule k A₁) := by
      rw [← hX.disjoint.eq_bot]
      exact ⟨hex, b.val.2.property⟩
    have hz : (b.val.2 : A₁) = 0 := by
      simpa only [Submodule.mem_bot] using hx
    have hbzero : b = 0 := Subtype.ext (Prod.ext h₁ (Subtype.ext hz))
    simpa only [Submodule.mem_bot] using hbzero
  have hsurj : Function.Surjective L := by
    rintro ⟨c, q⟩
    obtain ⟨z, rfl⟩ := B.mkQ_surjective q
    have hmem : (z : A₁) ∈ d₀.range ⊔ X := by
      rw [hX.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨a, ha, x, hx, hsum⟩ := Submodule.mem_sup.mp hmem
    have hxclosed : d₁ x = 0 := by
      have hh := congrArg d₁ hsum
      simpa [map_add, hclosed a ha, LinearMap.mem_ker.mp z.property] using hh
    let b : K := ⟨(c, ⟨x, hx⟩), hxclosed⟩
    let az : Z := ⟨a, hclosed a ha⟩
    have haz : az ∈ B := ha
    have heq : az + g b = z := Subtype.ext hsum
    refine ⟨b, Prod.ext rfl ?_⟩
    change B.mkQ (g b) = B.mkQ z
    have hzero : B.mkQ az = 0 := by
      change Submodule.Quotient.mk az = 0
      simpa only [Submodule.Quotient.mk_eq_zero] using haz
    rw [← heq, map_add, hzero, zero_add]
  exact ⟨LinearEquiv.ofBijective L ⟨hinj, hsurj⟩, fun b => rfl⟩
