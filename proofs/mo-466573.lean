import OMAStatements.S_mo_466573
import Mathlib

/-!
A star algebra isomorphism between star-ordered rings is an order isomorphism
(`StarRingEquivClass.instOrderIsoClass`). Hence it maps positive elements to positive
elements, sends `1` to `1`, maps self-adjoint monotone nets to self-adjoint monotone nets,
and maps a least upper bound of a net to the least upper bound of the image net.
Applying the normality of `ω` to the image net gives normality of `ω ∘ φ`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_466573.main := by
  intro N M _ _ _ _ _ _ _ _ φ ω hω
  obtain ⟨⟨hpos, h1⟩, hn⟩ := hω
  let e : N ≃o M := OrderIsoClass.toOrderIso φ
  refine ⟨⟨fun x hx => ?_, ?_⟩, ?_⟩
  · have h := OrderHomClass.mono φ hx
    rw [map_zero] at h
    exact hpos _ h
  · show ω (φ 1) = 1
    rw [map_one]
    exact h1
  · intro ι _ _ _ x a hsa hmono hlub
    have hr : Set.range (fun i => φ (x i)) = e '' Set.range x := Set.range_comp e x
    have hl : IsLUB (Set.range (fun i => φ (x i))) (φ a) := by
      rw [hr]
      exact e.isLUB_image'.mpr hlub
    exact hn ι (fun i => φ (x i)) (φ a) (fun i => (hsa i).map φ)
      (fun i j hij => OrderHomClass.mono φ (hmono hij)) hl
