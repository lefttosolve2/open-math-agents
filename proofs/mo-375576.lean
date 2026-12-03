import OMAStatements.S_mo_375576
import Mathlib

open OMA.S_mo_375576 IsLocalRing

theorem OMA.solution : type_of% @OMA.S_mo_375576.main := by
  have ht (A : Type) [CommRing A] : (∃ u : Aˣ, IsUnit ((u : A)^2-1)) → N A = ⊤ := by
    rintro ⟨u,v,hv⟩
    apply top_unique
    intro x _
    refine AddSubgroup.subset_closure ⟨u, (↑v⁻¹ : A)*x, ?_⟩
    calc
      x = (v : A) * ((↑v⁻¹ : A)*x) := by rw [← mul_assoc, Units.mul_inv, one_mul]
      _ = _ := by rw [hv]; ring
  have hb (A : Type) [CommRing A] (h : ∀ u : Aˣ, (u : A)^2 = 1) : N A = ⊥ := by
    apply le_antisymm _ bot_le
    apply (AddSubgroup.closure_le _).mpr
    rintro x ⟨u,a,rfl⟩
    simp [h]
  refine ⟨ht, ?_, hb _ (by decide), hb _ (by decide)⟩
  rintro A _ _ ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd⟩
  let good := fun z : ResidueField A => z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1
  have hg : ∃ z, good z := by
    by_contra hn
    have H (z : ResidueField A) : z = 0 ∨ z = 1 ∨ z = -1 := by
      by_contra h
      push Not at h
      exact hn ⟨z, h⟩
    rcases H a with e|e|e <;> rcases H b with f|f|f <;>
      rcases H c with g|g|g <;> rcases H d with k|k|k <;> subst a <;> subst b <;>
      subst c <;> subst d <;> contradiction
  obtain ⟨z,hz,hz1,hzm⟩ := hg
  obtain ⟨r,hr⟩ := residue_surjective z
  have hu := (residue_ne_zero_iff_isUnit r).mp (hr.symm ▸ hz)
  apply ht A
  refine ⟨hu.unit, ?_⟩
  rw [hu.unit_spec]
  apply (residue_ne_zero_iff_isUnit _).mp
  rw [map_sub, map_pow, map_one, hr, sub_ne_zero]
  intro h
  have hf : (z - 1) * (z + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hf with hf|hf
  · exact hz1 (sub_eq_zero.mp hf)
  · exact hzm (eq_neg_of_add_eq_zero_left hf)
