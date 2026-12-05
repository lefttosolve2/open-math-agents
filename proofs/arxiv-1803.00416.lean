import OMAStatements.S_arxiv_1803_00416
import Mathlib

open OMA.S_arxiv_1803_00416

lemma OMA.aux1803_comm {V : Type} (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    generator G u * generator G v = generator G v * generator G u := by
  have h1 : FreeGroup.of u * FreeGroup.of v * (FreeGroup.of v * FreeGroup.of u)⁻¹ ∈ relations G :=
    ⟨u, v, h, rfl⟩
  have h2 := PresentedGroup.one_of_mem h1
  simp only [map_mul, map_inv] at h2
  exact mul_inv_eq_one.mp h2

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_00416.main := by
  intro V W G H f
  classical
  have hφ : ∀ r ∈ relations G, FreeGroup.lift (fun v => generator H (f v)) r = 1 := by
    rintro r ⟨u, v, huv, rfl⟩
    have := OMA.aux1803_comm H (f.map_rel_iff.mpr huv)
    simp [this]
  let φ : ArtinGroup G →* ArtinGroup H := PresentedGroup.toGroup hφ
  let r : W → ArtinGroup G := fun w => if h : ∃ v, f v = w then generator G h.choose else 1
  have hr : ∀ v, r (f v) = generator G v := by
    intro v
    have h : ∃ v', f v' = f v := ⟨v, rfl⟩
    simp only [r, dif_pos h]
    rw [f.injective h.choose_spec]
  have hρ : ∀ x ∈ relations H, FreeGroup.lift r x = 1 := by
    rintro x ⟨u, v, huv, rfl⟩
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [mul_inv_eq_one]
    by_cases hu : ∃ u', f u' = u
    · by_cases hv : ∃ v', f v' = v
      · obtain ⟨u', rfl⟩ := hu
        obtain ⟨v', rfl⟩ := hv
        rw [hr, hr]
        exact OMA.aux1803_comm G (f.map_rel_iff.mp huv)
      · simp [r, hv]
    · simp [r, hu]
  let ρ : ArtinGroup H →* ArtinGroup G := PresentedGroup.toGroup hρ
  have hφof : ∀ v, φ (generator G v) = generator H (f v) := fun v => PresentedGroup.toGroup.of hφ
  have hρφ : ∀ a, ρ (φ a) = a := by
    have : ρ.comp φ = MonoidHom.id _ := by
      apply PresentedGroup.ext
      intro x
      have h1 : φ (PresentedGroup.of x) = generator H (f x) := hφof x
      have h2 : ρ (PresentedGroup.of (f x)) = r (f x) := PresentedGroup.toGroup.of hρ
      rw [MonoidHom.comp_apply, h1]
      show ρ (PresentedGroup.of (f x)) = _
      rw [h2, hr]
      rfl
    intro a
    exact DFunLike.congr_fun this a
  have hinj : Function.Injective φ := Function.LeftInverse.injective hρφ
  refine ⟨⟨⟨fun a => ⟨φ a.val, ?_⟩, ?_⟩, ?_⟩⟩
  · obtain ⟨v, g, hg⟩ := a.property
    refine ⟨f v, φ g, ?_⟩
    rw [hg, map_mul, map_mul, map_inv, hφof]
  · intro a b hab
    apply Subtype.ext
    apply hinj
    exact congrArg Subtype.val hab
  · intro a b
    show (_ ≠ _ ∧ Commute (φ a.val) (φ b.val)) ↔ (a ≠ b ∧ Commute a.val b.val)
    constructor
    · rintro ⟨hne, hc⟩
      refine ⟨fun h => hne (by rw [h]), ?_⟩
      have h1 : a.val * b.val = b.val * a.val := hinj (by rw [map_mul, map_mul]; exact hc.eq)
      exact h1
    · rintro ⟨hne, hc⟩
      refine ⟨fun h => hne ?_, hc.map φ⟩
      apply Subtype.ext
      apply hinj
      exact congrArg Subtype.val h
