import OMAStatements.S_arxiv_1803_00416

namespace OMA.P_arxiv_1803_00416

open OMA.S_arxiv_1803_00416

theorem solution : type_of% @OMA.S_arxiv_1803_00416.main := by
  intro V W G H φ
  classical
  -- Forward homomorphism f : ArtinGroup G →* ArtinGroup H
  let f : ArtinGroup G →* ArtinGroup H :=
    PresentedGroup.toGroup (f := fun v : V => generator H (φ v)) (by
      rintro r ⟨u, v, huv, rfl⟩
      have hadj : H.Adj (φ u) (φ v) := φ.map_rel_iff.mpr huv
      have hrel : FreeGroup.of (φ u) * FreeGroup.of (φ v) *
          (FreeGroup.of (φ v) * FreeGroup.of (φ u))⁻¹ ∈ relations H :=
        ⟨φ u, φ v, hadj, rfl⟩
      have h1 : PresentedGroup.mk (relations H)
          (FreeGroup.of (φ u) * FreeGroup.of (φ v) *
            (FreeGroup.of (φ v) * FreeGroup.of (φ u))⁻¹) = 1 :=
        PresentedGroup.one_of_mem hrel
      simpa [generator, PresentedGroup.of] using h1)
  -- Retraction r : ArtinGroup H →* ArtinGroup G sending φ v ↦ generator G v and w ∉ range φ ↦ 1
  let rGen : W → ArtinGroup G := fun w =>
    if hw : ∃ v : V, φ v = w then generator G hw.choose else 1
  have hrGen_apply : ∀ v : V, rGen (φ v) = generator G v := by
    intro v
    have hv : ∃ u : V, φ u = φ v := ⟨v, rfl⟩
    simp only [rGen, dif_pos hv]
    have hEq : hv.choose = v := φ.injective hv.choose_spec
    rw [hEq]
  let r : ArtinGroup H →* ArtinGroup G :=
    PresentedGroup.toGroup (f := rGen) (by
      rintro rel ⟨w₁, w₂, hw, rfl⟩
      have hlift_of : ∀ w : W, FreeGroup.lift rGen (FreeGroup.of w) = rGen w := fun w => by
        change FreeGroup.lift rGen (FreeGroup.mk [(w, true)]) = rGen w
        rw [FreeGroup.lift_mk]
        simp
      simp only [map_mul, map_inv, hlift_of]
      by_cases h1 : ∃ u : V, φ u = w₁
      · by_cases h2 : ∃ v : V, φ v = w₂
        · rcases h1 with ⟨u, rfl⟩
          rcases h2 with ⟨v, rfl⟩
          rw [hrGen_apply u, hrGen_apply v]
          have huv : G.Adj u v := φ.map_rel_iff.mp hw
          have hrel : FreeGroup.of u * FreeGroup.of v *
              (FreeGroup.of v * FreeGroup.of u)⁻¹ ∈ relations G :=
            ⟨u, v, huv, rfl⟩
          have h0 : PresentedGroup.mk (relations G)
              (FreeGroup.of u * FreeGroup.of v *
                (FreeGroup.of v * FreeGroup.of u)⁻¹) = 1 :=
            PresentedGroup.one_of_mem hrel
          simpa [generator, PresentedGroup.of] using h0
        · simp only [rGen, dif_neg h2, mul_one, one_mul, mul_inv_cancel]
      · simp only [rGen, dif_neg h1, one_mul, mul_one, mul_inv_cancel])
  have hrf : ∀ x : ArtinGroup G, r (f x) = x := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H w =>
      induction w using FreeGroup.induction_on with
      | C1 =>
        change r (f 1) = 1
        rw [map_one, map_one]
      | of v =>
        change r (f (PresentedGroup.of v)) = PresentedGroup.of v
        simp only [f, r, PresentedGroup.toGroup.of, generator, hrGen_apply]
      | inv_of v ih =>
        change r (f ((PresentedGroup.of v)⁻¹)) = (PresentedGroup.of v)⁻¹
        rw [map_inv, map_inv]
        exact congrArg Inv.inv ih
      | mul x y ihx ihy =>
        change r (f (PresentedGroup.mk (relations G) x * PresentedGroup.mk (relations G) y)) =
          PresentedGroup.mk (relations G) x * PresentedGroup.mk (relations G) y
        rw [map_mul, map_mul]
        exact congrArg₂ (· * ·) ihx ihy
  have hf_inj : Function.Injective f := Function.LeftInverse.injective hrf
  -- Map ExtensionVertex G → ExtensionVertex H
  let mapV : ExtensionVertex G → ExtensionVertex H := fun ⟨a, ha⟩ =>
    ⟨f a, by
      rcases ha with ⟨v, g, rfl⟩
      refine ⟨φ v, f g, ?_⟩
      simp only [map_mul, map_inv, f, generator, PresentedGroup.toGroup.of]⟩
  have hmapV_inj : Function.Injective mapV := by
    intro a b hab
    apply Subtype.ext
    exact hf_inj (congrArg Subtype.val hab)
  refine ⟨⟨⟨mapV, hmapV_inj⟩, ?_⟩⟩
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  simp only [extensionGraph, Function.Embedding.coeFn_mk, mapV]
  constructor
  · rintro ⟨hne, hcomm⟩
    refine ⟨fun h => hne (congrArg mapV h), ?_⟩
    have h1 := congrArg r hcomm
    simp only [map_mul, hrf] at h1
    exact h1
  · rintro ⟨hne, hcomm⟩
    refine ⟨fun h => hne (hmapV_inj h), ?_⟩
    change f a * f b = f b * f a
    rw [← map_mul, ← map_mul, hcomm]

end OMA.P_arxiv_1803_00416

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_00416.main :=
  OMA.P_arxiv_1803_00416.solution
