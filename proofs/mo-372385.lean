import OMAStatements.S_mo_372385
import Mathlib

/-!
Write `f` for the quotient map `R → R ⧸ I`. The image of `J` equals the image of `I ⊔ J`, and
the preimage of that image is `I ⊔ J`, because the kernel of `f` is `I`. Primality and
radicality pass to the image along a surjection whose kernel is contained in the ideal, and
they always pass to preimages.
-/

theorem OMA.solution : type_of% @OMA.S_mo_372385.main := by
  intro R _ I J
  have hf : Function.Surjective (Ideal.Quotient.mk I) := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker (Ideal.Quotient.mk I) = I := Ideal.mk_ker
  have hmap : Ideal.map (Ideal.Quotient.mk I) (I ⊔ J) = Ideal.map (Ideal.Quotient.mk I) J := by
    rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq]
  have hcomap : Ideal.comap (Ideal.Quotient.mk I) (Ideal.map (Ideal.Quotient.mk I) J)
      = I ⊔ J := by
    rw [Ideal.comap_map_of_surjective _ hf, ← RingHom.ker_eq_comap_bot, hker, sup_comm]
  have hle : RingHom.ker (Ideal.Quotient.mk I) ≤ I ⊔ J := by
    rw [hker]
    exact le_sup_left
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [← hmap]
    have := h
    exact Ideal.map_isPrime_of_surjective hf hle
  · rw [← hcomap]
    have := h
    exact Ideal.comap_isPrime _ _
  · rw [← hmap, ← Ideal.radical_eq_iff, ← Ideal.map_radical_of_surjective hf hle,
      Ideal.radical_eq_iff.mpr h]
  · rw [← hcomap]
    exact h.comap _
