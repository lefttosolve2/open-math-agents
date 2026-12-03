import OMAStatements.S_mo_466573
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_466573.main := by
  intro N M _ _ _ _ _ _ _ _ φ ω hω
  obtain ⟨⟨hpos, h1⟩, hn⟩ := hω
  let e : N ≃o M := OrderIsoClass.toOrderIso φ
  have he : ∀ x, e x = φ x := fun _ => rfl
  refine ⟨⟨fun x hx => ?_, ?_⟩, ?_⟩
  · have h0 : (0 : M) ≤ φ x := by
      rw [← he]
      have := e.monotone hx
      simpa [he] using this
    exact hpos _ h0
  · simp [h1]
  · intro ι _ _ _ x a hsa hmono hlub
    have hl : IsLUB (Set.range fun i => φ (x i)) (φ a) := by
      have h2 : (Set.range fun i => φ (x i)) = e '' Set.range x := by
        rw [← Set.range_comp]
        rfl
      rw [h2, ← he]
      exact (e.isLUB_image').2 hlub
    have hm : Monotone fun i => φ (x i) := fun i j hij => e.monotone (hmono hij)
    have := hn ι (fun i => φ (x i)) (φ a) (fun i => (hsa i).map φ) hm hl
    simpa using this
