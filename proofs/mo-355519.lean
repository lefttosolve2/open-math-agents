import OMAStatements.S_mo_355519
import Mathlib

open OMA.S_mo_355519

theorem OMA.solution : type_of% @OMA.S_mo_355519.main := by
  intro I J X _ _ U V
  refine ⟨?_, ?_, fun _ => Finset.subset_product, ?_⟩
  · intro s
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_, ?_⟩
      · intro i hi
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
        exact (hx p hp).1
      · intro j hj
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
        exact (hx p hp).2
    · rintro ⟨x, hu, hv⟩
      exact ⟨x, fun p hp => ⟨hu _ (Finset.mem_image_of_mem _ hp), hv _ (Finset.mem_image_of_mem _ hp)⟩⟩
  · intro s t
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, fun i hi => hx (.inl i) (Finset.inl_mem_disjSum.mpr hi),
        fun j hj => hx (.inr j) (Finset.inr_mem_disjSum.mpr hj)⟩
    · rintro ⟨x, hu, hv⟩
      refine ⟨x, ?_⟩
      rintro (i | j) h
      · exact hu i (Finset.inl_mem_disjSum.mp h)
      · exact hv j (Finset.inr_mem_disjSum.mp h)
  · intro s t hs ht
    exact ⟨Finset.product_image_fst ht, Finset.product_image_snd hs⟩
