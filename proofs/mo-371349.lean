import OMAStatements.S_mo_371349
import Mathlib
open AlgebraicGeometry OMA.S_mo_371349
theorem OMA.solution : type_of% @OMA.S_mo_371349.main := by
  have A (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : AffineProjectionFormula R S :=
    fun M N _ _ _ _ _ _ => ⟨TensorProduct.AlgebraTensorModule.cancelBaseChange R S S M N, fun _ _ _ => rfl⟩
  refine ⟨fun X Y f => ?_, A, A ℤ ℚ, fun hc => Int.not_isField (Ring.isField_iff_maximal_bot.2 ?_)⟩
  · have c (U : Set X) : setPush f U = (f '' Uᶜ)ᶜ := by ext; simp [setPush]; exact forall_congr' fun _ => not_imp_not.symm
    have fr (V : Set Y) (U : Set X) : setPush f (f ⁻¹' V ∪ U) = V ∪ setPush f U := by
      ext y; simp only [setPush, Set.mem_setOf_eq, Set.mem_union, Set.mem_preimage]
      by_cases hy : y ∈ V <;> simp only [hy, true_or, false_or] <;> [exact iff_of_true (fun x h => .inl (h ▸ hy)) trivial; exact forall₂_congr fun x h => by simp [h, hy]]
    have op (hc : IsClosedMap f) (U : Set X) (hu : IsOpen U) : IsOpen (setPush f U) := c U ▸ (hc _ hu.isClosed_compl).isOpen_compl
    refine ⟨fun hc V U hv hu => ?_, fun hc => ⟨op hc, fr⟩, fun h C hC => ?_⟩
    · change interior (setPush f _) = V ∪ interior (setPush f U)
      rw [(op hc _ ((f.continuous.isOpen_preimage _ hv).union hu)).interior_eq, (op hc _ hu).interior_eq, fr]
    · simpa [c] using h.1 Cᶜ hC.isOpen_compl
  · have H := hc {⟨⊥, Ideal.isPrime_bot⟩} ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 Ideal.bot_isMaximal)
    rw [Set.image_singleton, PrimeSpectrum.isClosed_singleton_iff_isMaximal] at H
    convert H
    ext; simp
