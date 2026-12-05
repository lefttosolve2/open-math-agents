import OMAStatements.S_arxiv_1803_00416

open OMA.S_arxiv_1803_00416

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_00416.main := by
  classical
  intro V W G H φ
  -- forward map
  have hΦ : ∀ r ∈ relations G,
      FreeGroup.lift (fun v => generator H (φ v)) r = 1 := by
    rintro r ⟨u, v, huv, rfl⟩
    have hadj : H.Adj (φ u) (φ v) := φ.map_rel_iff.mpr huv
    have hrel : FreeGroup.of (φ u) * FreeGroup.of (φ v) *
        (FreeGroup.of (φ v) * FreeGroup.of (φ u))⁻¹ ∈ relations H := ⟨φ u, φ v, hadj, rfl⟩
    have h1 := (PresentedGroup.one_of_mem (rels := relations H) hrel)
    simpa [generator, PresentedGroup.of] using h1
  let Φ : ArtinGroup G →* ArtinGroup H := PresentedGroup.toGroup hΦ
  -- retraction
  let ψ : W → ArtinGroup G := fun w =>
    if h : ∃ v, φ v = w then generator G h.choose else 1
  have hψφ : ∀ v, ψ (φ v) = generator G v := by
    intro v
    have h : ∃ v', φ v' = φ v := ⟨v, rfl⟩
    simp only [ψ, dif_pos h]
    rw [φ.injective h.choose_spec]
  have hcomm : ∀ u v, G.Adj u v → generator G u * generator G v = generator G v * generator G u := by
    intro u v huv
    have hrel : FreeGroup.of u * FreeGroup.of v *
        (FreeGroup.of v * FreeGroup.of u)⁻¹ ∈ relations G := ⟨u, v, huv, rfl⟩
    have h1 := (PresentedGroup.one_of_mem (rels := relations G) hrel)
    have h2 : generator G u * generator G v * (generator G v * generator G u)⁻¹ = 1 := by
      simpa [generator, PresentedGroup.of] using h1
    exact mul_inv_eq_one.mp h2
  have hρ : ∀ r ∈ relations H, FreeGroup.lift ψ r = 1 := by
    rintro r ⟨a, b, hab, rfl⟩
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [mul_inv_eq_one]
    by_cases ha : ∃ v, φ v = a
    · by_cases hb : ∃ v, φ v = b
      · obtain ⟨u, rfl⟩ := ha
        obtain ⟨v, rfl⟩ := hb
        rw [hψφ, hψφ]
        exact hcomm u v (φ.map_rel_iff.mp hab)
      · simp [ψ, hb]
    · simp [ψ, ha]
  let ρ : ArtinGroup H →* ArtinGroup G := PresentedGroup.toGroup hρ
  have hΦof : ∀ v, Φ (generator G v) = generator H (φ v) := fun v => PresentedGroup.toGroup.of hΦ
  have hρof : ∀ w, ρ (generator H w) = ψ w := fun w => PresentedGroup.toGroup.of hρ
  have hcomp : ρ.comp Φ = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro v
    show ρ (Φ (generator G v)) = generator G v
    rw [hΦof, hρof, hψφ]
  have hinj : Function.Injective Φ := by
    intro x y hxy
    have := congrArg ρ hxy
    have hx : ρ (Φ x) = x := DFunLike.congr_fun hcomp x
    have hy : ρ (Φ y) = y := DFunLike.congr_fun hcomp y
    rw [hx, hy] at this
    exact this
  let f : ExtensionVertex G → ExtensionVertex H := fun a =>
    ⟨Φ a.val, by
      obtain ⟨v, g, hvg⟩ := a.property
      refine ⟨φ v, Φ g, ?_⟩
      rw [hvg]; simp [hΦof]⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply hinj
    exact congrArg Subtype.val hab
  refine ⟨⟨⟨f, hf⟩, ?_⟩⟩
  intro a b
  show (f a ≠ f b ∧ Commute (f a).val (f b).val) ↔ (a ≠ b ∧ Commute a.val b.val)
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 (by rw [h]), ?_⟩
    apply hinj
    show Φ (a.val * b.val) = Φ (b.val * a.val)
    rw [map_mul, map_mul]
    exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 (hf h), ?_⟩
    show Φ a.val * Φ b.val = Φ b.val * Φ a.val
    rw [← map_mul, ← map_mul, h2.eq]
