import OMAStatements.S_arxiv_1803_00416
import Mathlib

open OMA.S_arxiv_1803_00416 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1803_00416.main := by
  intro V W G H e
  have gc {V : Type} (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
      (PresentedGroup.of u : ArtinGroup G) * .of v = .of v * .of u := by
    have h1 := PresentedGroup.one_of_mem (rels := relations G) ⟨u, v, h, rfl⟩
    simp only [map_mul, map_inv] at h1
    exact mul_inv_eq_one.mp h1
  have ex {V K : Type} [Group K] (G : SimpleGraph V) (f : V → K)
      (hf : ∀ u v, G.Adj u v → f u * f v = f v * f u) :
      ∃ g : ArtinGroup G →* K, ∀ v, g (.of v) = f v :=
    have hr : ∀ r ∈ relations G, FreeGroup.lift f r = 1 := by
      rintro r ⟨u, v, h, rfl⟩
      simp [hf u v h]
    ⟨PresentedGroup.toGroup hr, fun _ => PresentedGroup.toGroup.of hr⟩
  obtain ⟨φ, hφ⟩ := ex G (fun v => (.of (e v) : ArtinGroup H)) fun u v h =>
    gc H (e.map_rel_iff.2 h)
  obtain ⟨ρ, hρ⟩ := ex H (Function.extend e (fun v => (.of v : ArtinGroup G)) 1) fun a b hab => by
    by_cases ha : ∃ u, e u = a
    · by_cases hb : ∃ v, e v = b
      · obtain ⟨u, rfl⟩ := ha
        obtain ⟨v, rfl⟩ := hb
        simp only [e.injective.extend_apply]
        exact gc G (e.map_rel_iff.1 hab)
      · simp [Function.extend_apply' _ _ _ hb]
    · simp [Function.extend_apply' _ _ _ ha]
  have hl : Function.LeftInverse ρ φ := DFunLike.congr_fun
    (PresentedGroup.ext fun v => by simp [hφ, hρ, e.injective.extend_apply] :
      ρ.comp φ = MonoidHom.id _)
  have hinj := hl.injective
  let f : ExtensionVertex G → ExtensionVertex H :=
    Subtype.map φ fun a ⟨v, g, h⟩ => ⟨e v, φ g, by simp [h, generator, hφ]⟩
  have hf : Function.Injective f := Subtype.map_injective _ hinj
  exact ⟨⟨⟨f, hf⟩, fun {a b} => and_congr hf.ne_iff
    ⟨fun h => hinj (by rw [map_mul, map_mul]; exact h), fun h => Commute.map h φ⟩⟩⟩
