import OMAStatements.S_mo_214710
import Mathlib
open OMA.S_mo_214710
theorem OMA.solution : type_of% @OMA.S_mo_214710.main := by
  classical
  intro n K M _ _ _ ρ
  let X : (Word n →₀ M) →ₗ[K] M := Finsupp.lsum K fun w => if hw : w.Bijective then (ρ (.ofBijective w hw)).toLinearMap else 0
  have hX (w : Word n) a : X (Finsupp.single w a) = if hw : w.Bijective then ρ (.ofBijective w hw) a else 0 := by
    simp only [X, Finsupp.lsum_single]; split_ifs <;> rfl
  have ht (g : Equiv.Perm (Fin n)) a : term ρ (1 : Equiv.Perm (Fin n)) (ρ g a) = term ρ g a :=
    ((Submodule.Quotient.eq _).2 (show _ ∈ relations ρ from Submodule.subset_span ⟨id, g, a, rfl⟩)).symm
  refine ⟨term ρ (1 : Equiv.Perm (Fin n)), Function.LeftInverse.injective (g := (relations ρ).liftQ X ?_) fun a => ?_, le_antisymm ?_ (Submodule.span_le.2 ?_), ht⟩
  · rw [relations, Submodule.span_le]
    rintro _ ⟨w, g, a, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero, hX]
    split_ifs with h1 h2 h2
    · rw [show Equiv.ofBijective _ h1 = Equiv.ofBijective w h2 * g from Equiv.ext fun _ => rfl, map_mul]; rfl
    · exact (h2 ((Function.Bijective.of_comp_iff w g.bijective).1 h1)).elim
    · exact (h1 (h2.comp g.bijective)).elim
    · rfl
  · change X (Finsupp.single _ a) = a
    rw [hX, dif_pos ((1 : Equiv.Perm (Fin n)).bijective), show Equiv.ofBijective _ ((1 : Equiv.Perm (Fin n)).bijective) = 1 from Equiv.ext fun _ => rfl, map_one]; rfl
  · rintro _ ⟨a, rfl⟩; exact Submodule.subset_span ⟨1, a, rfl⟩
  · rintro _ ⟨g, a, rfl⟩; exact ⟨ρ g a, ht g a⟩
