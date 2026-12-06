import OMAStatements.S_mo_352373

open scoped TensorProduct

namespace OMA.S_mo_352373.Aux

variable {G : Type*} [Group G] [Fintype G] {U : Type*} [AddCommGroup U] [Module ℂ U]

/-- The group average of a representation. -/
noncomputable def avg (R : Representation ℂ G U) : U →ₗ[ℂ] U :=
  ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, R g

lemma avg_apply (R : Representation ℂ G U) (x : U) :
    avg R x = ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, R g x := by
  simp [avg]

lemma card_inv_smul_card (x : U) :
    ((Fintype.card G : ℂ)⁻¹) • ((Fintype.card G) • x) = x := by
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]

lemma avg_apply_R (R : Representation ℂ G U) (h : G) (x : U) :
    avg R (R h x) = avg R x := by
  rw [avg_apply, avg_apply]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun g => by simp [map_mul])

lemma avg_mem (R : Representation ℂ G U) (x : U) : avg R x ∈ R.invariants := fun h => by
  rw [avg_apply, map_smul, map_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun g => by simp [map_mul])

lemma avg_fix (R : Representation ℂ G U) (x : U) (hx : x ∈ R.invariants) : avg R x = x := by
  have hx' : ∀ g, R g x = x := hx
  rw [avg_apply]
  simp only [hx', Finset.sum_const, Finset.card_univ]
  exact card_inv_smul_card x

/-- The projection onto the invariants. -/
noncomputable def proj (R : Representation ℂ G U) : U →ₗ[ℂ] R.invariants :=
  (avg R).codRestrict R.invariants (avg_mem R)

end OMA.S_mo_352373.Aux

open OMA.S_mo_352373 OMA.S_mo_352373.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_352373.main := by
  intro m n h V W _ _ _ _ _ _ ρ η _ _ R
  refine ⟨proj R, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x
    exact Subtype.ext (avg_fix R x x.2)
  · intro i j x
    exact Subtype.ext (avg_apply_R R _ x)
  · intro σ τ
    set T : V ⊗[ℂ] W →ₗ[ℂ] V ⊗[ℂ] W := TensorProduct.map (ρ σ) (η τ) with hT
    have key : ∀ π : Equiv.Perm (Fin n),
        ρ.character (initialPerm h π * σ) * η.character (initialPerm h π * τ) =
          LinearMap.trace ℂ _ (R π ∘ₗ T) := by
      intro π
      simp only [Representation.character, map_mul]
      rw [← LinearMap.trace_tensorProduct', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        TensorProduct.map_comp]
      rfl
    have hcomp : ∑ π : Equiv.Perm (Fin n), (R π ∘ₗ T) = (∑ π : Equiv.Perm (Fin n), R π) ∘ₗ T := by
      ext x
      simp
    have hsum : ∑ π : Equiv.Perm (Fin n), R π =
        (n.factorial : ℂ) • (R.invariants.subtype ∘ₗ proj R) := by
      rw [proj, LinearMap.subtype_comp_codRestrict, avg, smul_smul, Fintype.card_perm,
        Fintype.card_fin, mul_inv_cancel₀ (by exact_mod_cast (Nat.factorial_pos n).ne'),
        one_smul]
    rw [Finset.sum_congr rfl (fun π _ => key π), ← map_sum, hcomp, hsum, LinearMap.smul_comp,
      map_smul, smul_eq_mul, LinearMap.comp_assoc, LinearMap.trace_comp_comm']
    rfl
  · intro q ⟨hq1, hq2, _⟩
    have hqR : ∀ g : Equiv.Perm (Fin n), ∀ x, q (R g x) = q x := by
      intro g
      refine Equiv.Perm.swap_induction_on g ?_ ?_
      · intro x
        simp
      · intro f a b _ ih x
        rw [map_mul, Module.End.mul_apply, hq2, ih]
    refine LinearMap.ext fun x => ?_
    have h1 : q (avg R x) = q x := by
      rw [avg_apply, map_smul, map_sum]
      simp only [hqR, Finset.sum_const, Finset.card_univ]
      exact card_inv_smul_card (q x)
    have h2 := hq1 ⟨avg R x, avg_mem R x⟩
    rw [← h1]
    exact h2
