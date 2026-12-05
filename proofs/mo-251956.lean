import OMAStatements.S_mo_251956
import Mathlib

open scoped IsMulCommutative

theorem OMA.solution : type_of% @OMA.S_mo_251956.main := by
  intro n hn G hfin hcomm hfree
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let S : Set (Matrix (Fin n) (Fin n) ℂ) := {M | ∃ A ∈ G, (A : Matrix (Fin n) (Fin n) ℂ) = M}
  have hS : ∀ a ∈ S, ∀ b ∈ S, a * b = b * a := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    rw [← Units.val_mul, ← Units.val_mul, hcomm A hA B hB]
  have := Algebra.isMulCommutative_adjoin ℂ hS
  have : Nontrivial (Algebra.adjoin ℂ S) :=
    ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (Algebra.adjoin ℂ S)
  let := Ideal.Quotient.field m
  let ι : G →* Algebra.adjoin ℂ S :=
    { toFun := fun g => ⟨((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ),
        Algebra.subset_adjoin ⟨g, g.2, rfl⟩⟩
      map_one' := rfl
      map_mul' := fun a b => rfl }
  let f : G →* (Algebra.adjoin ℂ S ⧸ m) := (Ideal.Quotient.mk m).toMonoidHom.comp ι
  refine isCyclic_of_injective_ringHom f ((injective_iff_map_eq_one f).mpr fun g hg => ?_)
  by_contra hne
  have hne' : (g : Matrix.GeneralLinearGroup (Fin n) ℂ) ≠ 1 := fun h => hne (Subtype.ext h)
  have hunit := hfree g g.2 hne'
  have hkpos : 0 < orderOf g := orderOf_pos g
  have hA : ∑ i ∈ Finset.range (orderOf g),
      ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) ^ i = 0 := by
    have h1 := mul_geom_sum ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
      (orderOf g)
    have h2 : ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) ^ orderOf g
        = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← Subgroup.coe_pow, pow_orderOf_eq_one]
      rfl
    rw [h2, sub_self] at h1
    exact (hunit.mul_right_eq_zero).mp h1
  have hsum : ∑ i ∈ Finset.range (orderOf g), (ι g) ^ i = 0 := by
    apply Subtype.val_injective
    rw [← Subalgebra.coe_val, map_sum]
    simp only [map_pow]
    exact hA
  have h3 := congrArg (Ideal.Quotient.mk m) hsum
  rw [map_sum] at h3
  simp only [map_pow] at h3
  have hφ : Ideal.Quotient.mk m (ι g) = 1 := hg
  rw [hφ] at h3
  simp at h3
  let ψ : ℂ →+* (Algebra.adjoin ℂ S ⧸ m) :=
    (Ideal.Quotient.mk m).comp (algebraMap ℂ (Algebra.adjoin ℂ S))
  have h4 : ψ (orderOf g : ℂ) = ψ 0 := by
    rw [map_natCast, map_zero]
    exact h3
  have h5 : (orderOf g : ℂ) = 0 := ψ.injective h4
  exact hkpos.ne' (by exact_mod_cast h5)
