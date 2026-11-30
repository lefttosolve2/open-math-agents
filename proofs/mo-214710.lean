import OMAStatements.S_mo_214710
import Mathlib

open OMA.S_mo_214710 in
theorem OMA.solution : type_of% @OMA.S_mo_214710.main := by
  intro n K M _ _ _ ρ
  classical
  let f : Word n → M →ₗ[K] M := fun w =>
    if h : Function.Bijective w then (ρ (Equiv.ofBijective w h)).toLinearMap else 0
  have key : ∀ (w : Word n) (g : Equiv.Perm (Fin n)) (a : M),
      f (w ∘ g) a = f w (ρ g a) := by
    intro w g a
    by_cases h : Function.Bijective w
    · have h2 : Function.Bijective (w ∘ g) := h.comp (Equiv.bijective g)
      have h3 : Equiv.ofBijective (w ∘ g) h2 = Equiv.ofBijective w h * g := by
        ext x; rfl
      have e1 : f (w ∘ g) = (ρ (Equiv.ofBijective (w ∘ g) h2)).toLinearMap := dif_pos h2
      have e2 : f w = (ρ (Equiv.ofBijective w h)).toLinearMap := dif_pos h
      rw [e1, e2, h3, map_mul]
      rfl
    · have h2 : ¬ Function.Bijective (w ∘ g) := by
        intro h2
        apply h
        have := h2.comp (Equiv.bijective g.symm)
        convert this using 1
        ext x; simp
      have e1 : f (w ∘ g) = 0 := dif_neg h2
      have e2 : f w = 0 := dif_neg h
      rw [e1, e2]
      rfl
  have hφ : relations ρ ≤ LinearMap.ker (Finsupp.lsum K f) := by
    rw [relations, Submodule.span_le]
    rintro z ⟨w, g, a, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
    rw [Finsupp.lsum_single, Finsupp.lsum_single]
    exact key w g a
  have hrel : ∀ (g : Equiv.Perm (Fin n)) (a : M),
      term ρ (⇑g) a = term ρ id (ρ g a) := by
    intro g a
    show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq]
    exact Submodule.subset_span ⟨id, g, a, rfl⟩
  have hq : ∀ a, ((relations ρ).liftQ (Finsupp.lsum K f) hφ) (term ρ id a) = a := by
    intro a
    show Finsupp.lsum K f (Finsupp.single id a) = a
    rw [Finsupp.lsum_single]
    have e1 : f id = (ρ (Equiv.ofBijective id Function.bijective_id)).toLinearMap :=
      dif_pos Function.bijective_id
    have h1 : Equiv.ofBijective (id : Fin n → Fin n) Function.bijective_id = 1 := by
      ext x; rfl
    rw [e1, h1]
    simp
  refine ⟨term ρ id, ?_, ?_, fun g a => (hrel g a).symm⟩
  · intro a b hab
    have := congrArg ((relations ρ).liftQ (Finsupp.lsum K f) hφ) hab
    rwa [hq, hq] at this
  · apply le_antisymm
    · rintro _ ⟨a, rfl⟩
      apply Submodule.subset_span
      exact ⟨1, a, ((hrel 1 a).trans (by simp)).symm⟩
    · apply Submodule.span_le.2
      rintro _ ⟨g, a, rfl⟩
      exact ⟨ρ g a, (hrel g a).symm⟩
